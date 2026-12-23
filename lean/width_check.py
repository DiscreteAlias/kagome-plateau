#!/usr/bin/env python3
"""External integer recomputation of the two inputs to Result.lean.

Uses the two unmodified signed vectors from width-29-v1. Label spins as
in Plane.lean, reconstruct all incident triangles, and sum over spectator
sets as in Integer.lean. This test does not create a Lean certificate.
"""
from collections import Counter
from fractions import Fraction
from gzip import decompress
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import iter_unpack

DATA = Path(__file__).resolve().parent / "width29"
FILES = (
    ("heisenberg", "bef7aaddd836d62b58096c4df52e822aee6dd022a0947c027db77c8ad705befd",
     118755, 24209798462, -117005909084, 1037375469, Fraction(210, 1000)),
    ("nonadjacent", "df1ed588e5159614cf8ff48886a059f6f6a08121e772d95ae3a7ab7a9104b78f",
     32425, 19423135533, -91148538298, 0, Fraction(308, 1000)),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def ring(x, y):
    # The six doubled midpoint offsets run counterclockwise from (1, 0).
    return [("E", x, y), ("N", x, y), ("D", x-1, y),
            ("E", x-1, y), ("N", x, y-1), ("D", x, y-1)]


def incident(site):
    s, x, y = site
    return (x, y, False), (x-(s == "N"), y-(s == "E"), True)


def triangle(x, y, down):
    if down:
        return ("E", x, y+1), ("N", x+1, y), ("D", x, y)
    return ("E", x, y), ("D", x, y), ("N", x, y)


def geometry():
    centers = [(0, 0), (1, 1), (-1, 2), (0, 3)]
    sites = [e for xy in centers for e in ring(*xy)]
    sites += [("D", 0, 0), ("E", -1, 1), ("E", 0, 2), ("N", 0, 1), ("D", -1, 2)]
    label = dict(zip(sites, range(29)))
    faces = {f for e in sites for f in incident(e)}
    bonds = []
    for f in sorted(faces):
        a, b, c = triangle(*f)
        bonds.extend([(a, b), (b, c), (c, a)])
    require(len(label) == 29 and len(faces) == 24 and
            len(bonds) == len({frozenset(t) for t in bonds}) == 72, "patch multiplicities")
    edges = [(1 << label[a], 1 << label[b]) for a, b in bonds if a in label and b in label]
    outer = Counter(i for t in bonds for i in t if i not in label)
    require(len(edges) == 44 and len(outer) == 14 and set(outer.values()) == {2}, "boundary")
    print("Chart: 29 active sites, 24 triangles, 44 internal and 28 outward bonds, 14 neighbours.")
    return edges


def shared_spin():
    """Direct Pauli-matrix test at L=12, including off-diagonal overlaps.

    Each pair denotes a Gaussian integer. Use four times the absolute
    energy, with no vacuum subtraction inside the evaluator.
    """
    def wrap(i):
        kind, x, y = i
        return kind, x % 12, y % 12

    bonds = []
    for x in range(12):
        for y in range(12):
            for down in (False, True):
                a, b, c = map(wrap, triangle(x, y, down))
                bonds.extend((frozenset((a, b)), frozenset((b, c)), frozenset((c, a))))
    degrees = Counter(i for edge in bonds for i in edge)
    require(len(set(bonds)) == len(bonds) == 864, "periodic bond list")
    require(len(degrees) == 432 and set(degrees.values()) == {4}, "periodic degrees")
    mid = ("D", 1, 1)
    a, b = ("E", 1, 1), ("N", 1, 1)
    c, d = ("E", 1, 2), ("N", 2, 1)
    star = {i for edge in bonds if mid in edge for i in edge if i != mid}
    require(star == {a, b, c, d}, "four neighbours")
    empty = frozenset()
    vac = {empty: (1, 0)}

    def absolute(p, delta, h, skip=None):
        energy = mass = 0
        for w, (r, s) in p.items():
            weight = r*r + s*s
            mass += weight
            energy -= 2*h*(432 - 2*len(w))*weight
            for edge in bonds:
                if edge == skip:
                    continue
                odd = len(w & edge) == 1
                energy += (-delta if odd else delta)*weight
                if odd:
                    t, u = p.get(w ^ edge, (0, 0))
                    energy += 2*(r*t + s*u)
        return Fraction(energy, 4*mass)

    def product(p, q):
        result = {}
        for w, (r, s) in p.items():
            for z, (t, u) in q.items():
                require(not w & z and w | z not in result, "overlapping active factors")
                result[w | z] = (r*t - s*u, r*u + s*t)
        return result

    def factor(i, j):
        return {empty: (1, 2), frozenset([i]): (3, -1),
                frozenset([j]): (-2, 4), frozenset([i, j]): (1, -3)}

    p, q = factor(a, b), factor(c, d)
    together = product(p, q)
    for delta, h in ((1, 3), (2, -1), (0, 2)):
        e = absolute(together, delta, h)
        base = absolute(vac, delta, h)
        require(base == 216*(delta - h), "polarized baseline")
        require(e == absolute(p, delta, h) + absolute(q, delta, h) - base,
                "shared frozen site spoils additivity")
    missed = frozenset([mid, d])
    require(absolute(vac, 1, 3) - absolute(vac, 1, 3, missed) == Fraction(1, 4),
            "omitted bond")
    # Disjoint single-site supports can still be adjacent. The occupied
    # pair across the two factors costs a further Delta in this example.
    i, j = {frozenset([a]): (1, 0)}, {frozenset([mid]): (1, 0)}
    error = (absolute(product(i, j), 2, 3) + absolute(vac, 2, 3)
             - absolute(i, 2, 3) - absolute(j, 2, 3))
    require(error == 2, "a direct active bond must break the formula here")
    print("432 spins: complex factors add. Omitting a bond costs 1/4. Active cross-bond error at Delta=2: 2.")


def masks(k):
    for row in combinations(range(29), k):
        yield sum(1 << i for i in row)


def check(edges, name, digest, count, d, t, p, threshold):
    data = (DATA / (name + ".i16.gz")).read_bytes()
    require(sha256(data).hexdigest() == digest, "different input file: " + name)
    raw = decompress(data)
    require(len(raw) == 2*count, "vector length")
    values = (x for (x,) in iter_unpack("<h", raw))
    table = {}
    norm = pairs = hopping = 0
    for w in masks(5):
        occupied = sum(1 for i, j in edges if w & i and w & j)
        if occupied and name == "nonadjacent":
            continue
        a = next(values)
        table[w] = a
        norm += a*a
        pairs += a*a*occupied
    require(len(table) == count and next(values, None) is None, "unused or missing amplitude")
    # Both endpoints must be absent from the four spectators. Off-patch
    # endpoints have identically zero amplitude. Each internal swap is read once.
    for w in masks(4):
        for i, j in edges:
            if not w & (i | j):
                hopping += table.get(w | i, 0) * table.get(w | j, 0)
    require((norm, hopping, pairs) == (d, t, p), "incorrect D, T or P")
    value = Fraction(5*norm + hopping + pairs, norm)
    require(0 < value < threshold, "decimal comparison")
    print(f"{name}: {len(table)} entries, D={norm}, T={hopping}, P={pairs}, at Delta=1: {value}")


if __name__ == "__main__":
    shared_spin()
    internal = geometry()
    for case in FILES:
        check(internal, *case)
    print("PASS  Both numerical premises reproduced externally. Lean certificates remain open.")
