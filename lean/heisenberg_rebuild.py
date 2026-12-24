#!/usr/bin/env python3
"""Recreate the data literal and all prefix and bond proof blocks.

Uses the original five-subset amplitudes, the patch geometry and the
non-numerical headers of the supplied Lean modules. No Lean installation
is needed. By default nothing is written. With --output NEW_DIRECTORY,
write reconstructed copies for inspection, without editing the sources.
"""
from argparse import ArgumentParser
from pathlib import Path

from heisenberg_check import SRC, RADIX, original, ledger, require
from width_check import geometry


def payload(rows):
    # Prefix notation. At depth d the high branch selects site d.
    tokens = []
    values = iter(v for _, v in rows)

    def visit(n, remaining):
        if not 0 <= remaining <= n:
            tokens.append("Z")
        elif n == 0:
            tokens.append(str(next(values)))
        else:
            tokens.append("B")
            visit(n - 1, remaining - 1)
            visit(n - 1, remaining)

    visit(29, 5)
    require(next(values, None) is None, "unused coefficients")
    return "\n".join(" ".join(tokens[i:i+100]) for i in range(0, len(tokens), 100))


def prefix_proofs(rows):
    blocks = []

    def visit(subset, path, tree):
        i, k = len(path), path.count("1")
        name = "chunk" + path
        norm = sum(v*v for _, v in subset)
        claim = f"Chunk {tree} {29-i} {k} {len(subset)} {norm}"
        # The split threshold only controls the size of a single reduction.
        if len(subset) <= 5500:
            proof = "⟨by decide +kernel,by decide +kernel,by decide +kernel⟩"
        else:
            lo = visit([(w, v) for w, v in subset if not w & (1 << i)],
                       path + "0", f"(child false {tree})")
            hi = visit([(w, v) for w, v in subset if w & (1 << i)],
                       path + "1", f"(child true {tree})")
            proof = f"join {tree} (n:={28-i}) (k:={k}) (by decide +kernel) {lo} {hi}"
        blocks.append(f"theorem {name} :\n    {claim} :=\n  {proof}\n\n")
        return name

    visit(rows, "", "stateTree")
    require(len(blocks) == 99, "prefix count")
    return "".join(blocks)


def bond_proofs(bonds, table):
    for i, j in bonds:
        for name, value in zip(("hop", "pair"), table[min(i, j), max(i, j)], strict=True):
            gates = ["free"] * 29
            gates[i], gates[j] = ("both", "both") if name == "pair" else ("left", "right")
            yield (f"theorem {name}_{i}_{j} :\n    twin [{','.join(gates)}] "
                   f"stateTree % radix = {value % RADIX} := by decide +kernel\n\n")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="create a new directory for the copies")
    out = parser.parse_args().output
    if out is not None:
        out.mkdir(exist_ok=False)
    mismatches = []

    def compare(stem, opening, closing, body):
        path = SRC / (stem + ".lean")
        source = path.read_text(encoding="utf-8")
        start = source.index(opening) + len(opening)
        stop = source.index(closing, start)
        fresh = (source[:start] + body + source[stop:]).encode("utf-8")
        if out is not None:
            (out / path.name).write_bytes(fresh)
        if fresh != path.read_bytes():
            mismatches.append(path.name)

    rows = original()
    compare("Vector", 'let s := "', '"', payload(rows))
    end = "end Kagome.Isotropic"
    compare("Chunks", "open Kagome.Local29\n\n", end, prefix_proofs(rows))
    table = ledger(rows)
    bonds = [(a.bit_length() - 1, b.bit_length() - 1) for a, b in geometry()]
    bonds.sort(key=lambda edge: (max(edge), min(edge)))
    for group in range(11):
        selected = bonds[4*group:4*group+4]
        compare(f"Rows{group}", "open Kagome.Local29.Gate\n\n", end,
                "".join(bond_proofs(selected, table)))
    require(not mismatches, "regeneration differs in " + ", ".join(mismatches))
    print("PASS  Rebuilt all 118,755 leaves, 99 prefix proofs and 88 bond proofs in 13 files.")


if __name__ == "__main__":
    main()
