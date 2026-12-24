#!/usr/bin/env python3
"""Compare the published byte stream with the source and optionally the compiled term.

This test is deliberately outside the proof. It enumerates independent
five-sets by disjointness of incident triangles and evaluates swaps from
the five-set side, without reproducing the Lean contraction algorithm.
"""
import argparse
from gzip import decompress
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import re
from struct import iter_unpack
import subprocess

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "Kagome" / "Certificate"
DIGEST = "df1ed588e5159614cf8ff48886a059f6f6a08121e772d95ae3a7ab7a9104b78f"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def labels():
    order = []
    for x, y in [(0, 0), (1, 1), (-1, 2), (0, 3)]:
        order.extend([("east", x, y), ("north", x, y), ("diag", x-1, y),
                      ("east", x-1, y), ("north", x, y-1), ("diag", x, y-1)])
    order.extend([("diag", 0, 0), ("east", -1, 1), ("east", 0, 2),
                  ("north", 0, 1), ("diag", -1, 2)])
    text = (SRC / "Sites.lean").read_text(encoding="utf-8").split("def positions :", 1)[1]
    source = re.findall(r"(east|north|diag) \((-?\d+),(-?\d+)\)", text.split("]", 1)[0])
    require([(s, int(x), int(y)) for s, x, y in source] == order, "physical labels differ")
    return order


def original():
    blob = (ROOT / "width29" / "nonadjacent.i16.gz").read_bytes()
    require(sha256(blob).hexdigest() == DIGEST, "different compressed file")
    raw = decompress(blob)
    require(len(raw) == 64850, "incorrect size")
    # Each kagome site lies on two faces. Two occupied sites may share neither.
    faces = [{(0, x, y), (1, x - (s == "north"), y - (s == "east"))}
             for s, x, y in labels()]
    words = [sum(1 << i for i in subset) for subset in combinations(range(29), 5)
             if len(set().union(*(faces[i] for i in subset))) == 10]
    edges = [(i, j) for i, j in combinations(range(29), 2) if faces[i] & faces[j]]
    require(len(edges) == 44 and len(words) == 32425, "geometry or independent sets differ")
    vector = [x for (x,) in iter_unpack("<h", raw)]
    require(vector.count(0) == 704, "zero count differs")
    return list(zip(words, vector, strict=True)), edges


def source_rows(directory=SRC):
    text = (directory / "Vector.lean").read_text(encoding="utf-8")
    tokens = iter(text.split('let s := "', 1)[1].split('"', 1)[0].split())
    rows = []

    def visit(depth, bits):
        token = next(tokens, None)
        require(token is not None, "truncated tree")
        if token == "Z":
            return
        if token == "B":
            require(depth < 29, "fork past final site")
            visit(depth + 1, bits | (1 << depth))
            visit(depth + 1, bits)
        else:
            require(depth == 29, "premature leaf")
            rows.append((bits, int(token)))

    visit(0, 0)
    require(next(tokens, None) is None, "trailing tree data")
    return rows


def compiled_rows(*options):
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                             "DumpWitness.lean", *options], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            check=True)
    return [tuple(map(int, line.split())) for line in result.stdout.splitlines()]


def compare(tag, expected, actual):
    require(len(actual) == len(expected), f"{tag} length {len(actual)} vs {len(expected)}")
    for i, (left, right) in enumerate(zip(expected, actual, strict=True)):
        require(left == right, f"{tag} mismatch at zero-based index {i}: {left} vs {right}")


def verify_bonds(rows, edges):
    tab = dict(rows)
    scores = {}
    for i, j in edges:
        a, b = 1 << i, 1 << j
        scores[i, j] = sum(v * tab.get(w ^ a ^ b, 0) for w, v in rows if w & a and not w & b)
    norm = sum(v*v for _, v in rows)
    pair = sum(v*v for w, v in rows for i, j in edges if (w >> i) & (w >> j) & 1)
    require((norm, sum(scores.values()), pair) == (19423135533, -91148538298, 0),
            "wrong aggregate D, T or P")
    # Match each individual kernel reduction target, including the two endpoints.
    found = {}
    for path in [SRC / "Checks.lean", *sorted(SRC.glob("Rows*.lean"))]:
        text = path.read_text(encoding="utf-8")
        for ops, value in re.findall(r"score \[([a-z,]+)\] witness = (-?\d+)", text):
            gates = ops.split(",")
            flags = [(i, g) for i, g in enumerate(gates) if g != "free"]
            require(len(gates) == 29, "wrong gate count")
            if not flags:
                key = "norm"
            else:
                i, j = [i for i, _ in flags]
                kinds = sorted(g for _, g in flags)
                require(kinds in (["left", "right"], ["both", "both"]), "invalid forced sites")
                key = (i, j, kinds[0] == "both")
            require(key not in found, f"repeated row {key}")
            found[key] = int(value)
    expected = {(i, j, False): v for (i, j), v in scores.items()}
    expected.update({(i, j, True): 0 for i, j in edges})
    expected["norm"] = norm
    require(found == expected, "row targets differ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiled", action="store_true", help="also inspect the built Lean term")
    args = parser.parse_args()
    expected, edges = original()
    compare("source", expected, source_rows())
    print("PASS  All 32,425 masks and signed values in source order, including 704 zeros.")
    if args.compiled:
        compare("compiled", expected, compiled_rows())
        print("PASS  Compiled witness constructors match all 32,425 entries of nonadjacent.i16.gz.")
    verify_bonds(expected, edges)
    print("PASS  One norm, 44 swaps and 44 occupied-pair rows agree with direct enumeration.")


if __name__ == "__main__":
    main()
