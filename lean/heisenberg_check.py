#!/usr/bin/env python3
"""Trace the original 29-site Heisenberg file to the signed Lean witness.

Enumeration starts from five occupied sites and swaps two bits. The
production proof uses a tree contraction and four spectators. This script
serves as a separate data and arithmetic check, outside the Lean kernel.
"""
import argparse
from gzip import decompress
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
from struct import iter_unpack

from certificate_check import compare, compiled_rows, labels, require, source_rows

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Kagome" / "Heisenberg"
DIGEST = "bef7aaddd836d62b58096c4df52e822aee6dd022a0947c027db77c8ad705befd"
RADIX = 2**64


def original():
    packed = (ROOT / "width29" / "heisenberg.i16.gz").read_bytes()
    require(sha256(packed).hexdigest() == DIGEST, "unexpected compressed vector")
    raw = decompress(packed)
    require(len(raw) == 2*118755, "wrong number of signed 16-bit entries")
    values = [a for a, in iter_unpack("<h", raw)]
    require(values.count(0) == 14296 and (min(values), max(values)) == (-4090, 4096),
            "coefficient range or zeros differ")
    words = (sum(1 << i for i in group) for group in combinations(range(29), 5))
    return list(zip(words, values, strict=True))


def ledger(rows):
    # A physical bond is a shared triangle of two sites. Count it only once.
    faces = [{(0, x, y), (1, x - (s == "north"), y - (s == "east"))}
             for s, x, y in labels()]
    lookup = dict(rows)
    table = {}
    for i, j in combinations(range(29), 2):
        if not faces[i] & faces[j]:
            continue
        a, b = 1 << i, 1 << j
        move = pair = swaps = occupied = 0
        for word, v in rows:
            if word & a:
                if word & b:
                    pair += v*v
                    occupied += 1
                else:
                    move += v * lookup[word ^ a ^ b]
                    swaps += 1
        require((swaps, occupied) == (17550, 2925), f"counts at {i},{j}")
        table[i, j] = (move, pair)
    require(len(table) == 44, "internal bond count")
    return table


def twice_triangle_energy(rows):
    # At Delta = 1 and h = 3 the diagonal on a triangle with r flips
    # is r^2 in doubled units. The off-diagonal is 1 for each exchange.
    # Equal exterior masks in this fixed sector have equal r. Distinct
    # patterns of weight 1 or 2 on three sites differ by one exchange.
    triangles = {}
    for i, (s, x, y) in enumerate(labels()):
        for face in [(0, x, y), (1, x - (s == "north"), y - (s == "east"))]:
            triangles[face] = triangles.get(face, 0) | (1 << i)
    require(len(triangles) == 24, "incident triangles")
    energy = 0
    for face in triangles.values():
        sums = {}
        for word, amplitude in rows:
            r = (word & face).bit_count()
            if r:
                key = word & ~face
                sums[key] = sums.get(key, 0) + amplitude
                energy += (r*r - 1) * amplitude * amplitude
        energy += sum(value*value for value in sums.values())
    return energy


def recorded_rows(table):
    goals = {}
    for path in sorted(SRC.glob("Rows*.lean")):
        text = path.read_text(encoding="utf-8")
        pattern = (r"theorem ((hop|pair)_(\d+)_(\d+)) :\s+twin \[([a-z,]+)\] "
                   r"stateTree % radix = (\d+) := by decide \+kernel")
        for name, kind, u, v, ops, residue in re.findall(pattern, text):
            i, j = int(u), int(v)
            gates = ["free"] * 29
            gates[i], gates[j] = ("left", "right") if kind == "hop" else ("both", "both")
            require(gates == ops.split(","), f"wrong endpoints at {name}")
            value = table[min(i, j), max(i, j)][kind == "pair"]
            require(int(residue) == value % RADIX and abs(value) <= 2**53,
                    f"residue at {name}")
            require(name not in goals, f"duplicate {name}")
            goals[name] = value
    require(len(goals) == 88, "missing residues")
    assembly = (SRC / "Assembly.lean").read_text(encoding="utf-8")
    signed = re.findall(r"signed bounded (\w+) \((-?\d+)\)", assembly)
    require(len(signed) == 88 and {name: int(n) for name, n in signed} == goals,
            "signed recovery differs")
    expected = {(kind, i, j) for kind in ["hop", "pair"] for i, j in table}
    actual = {(kind, min(int(i), int(j)), max(int(i), int(j)))
              for kind, i, j in (name.split("_") for name in goals)}
    require(actual == expected, "bond coverage")


def render(table):
    return "i,j,hopping,pair,signed_sum\n" + "".join(
        f"{i},{j},{t},{p},{t+p}\n" for (i, j), (t, p) in sorted(table.items()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiled", action="store_true", help="inspect the built Lean definition")
    parser.add_argument("--csv", action="store_true", help="write the freshly calculated rows to stdout")
    args = parser.parse_args()
    rows = original()
    compare("source", rows, source_rows(SRC))
    if args.compiled:
        compare("compiled", rows, compiled_rows("--heisenberg"))
    table = ledger(rows)
    recorded_rows(table)
    norm = sum(v*v for _, v in rows)
    move = sum(t for t, _ in table.values())
    pair = sum(p for _, p in table.values())
    require((norm, move, pair) == (24209798462, -117005909084, 1037375469), "D, T or P changed")
    numerator = 5*norm + move + pair
    doubled = twice_triangle_energy(rows)
    require(doubled == 2*numerator, "triangle quadratic forms disagree")
    margin = 210*norm - 1000*numerator
    require((numerator, margin) == (5080458695, 3598982020) and margin > 0, "decimal comparison")
    if args.csv:
        print(render(table), end="")
        return
    require(render(table) == (ROOT / "records" / "heisenberg.csv").read_text(encoding="ascii"),
            "bond ledger differs")
    print("PASS  All 118,755 five-subsets and signed amplitudes, including 14,296 zeros.")
    if args.compiled:
        print("PASS  Compiled stateTree matches every entry of heisenberg.i16.gz.")
    print("PASS  All 44 swaps and 44 pair rows match the signed and residue targets.")
    print(f"PASS  D={norm}, T={move}, P={pair}.")
    print(f"PASS  Direct sum of all 24 triangle forms gives twice the energy numerator {doubled}.")
    print(f"PASS  {numerator}/{norm} < 210/1000. Cross-product margin {margin}.")


if __name__ == "__main__":
    main()
