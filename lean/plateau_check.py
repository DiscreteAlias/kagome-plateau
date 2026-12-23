#!/usr/bin/env python3
"""Small finite controls independent of the Lean terms. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

from color_check import Torus
from hnf_check import require


def triangles(t):
    _, b, _ = t.basis
    for x in t.X:
        i, j = divmod(x, b)
        yield 3*x, 3*x+1, 3*x+2
        yield 3*t.pt(i, j+1), 3*t.pt(i+1, j)+1, 3*x+2


def state(t, a):
    # Expand the product before normalizing. Bit i means spin i is down.
    centers = [x for x in t.X if t.hue[x] == a]
    psi = {}
    for choice in product(*(sorted(t.star[x]) for x in centers)):
        w = sum(1 << e for e in choice)
        require(w.bit_count() == t.q and w not in psi, "occupation", w)
        psi[w] = prod(1 if t.hue[t.ends[e][0]] == a else -1 for e in choice)
    require(sum(v*v for v in psi.values()) == 6**t.q, "norm")
    mark = sum(1 << (3*x+(j == 0)) for j, x in enumerate(centers))
    return psi, mark


def test_crystals(t):
    n, q = len(t.ends), t.q
    faces = list(triangles(t))
    require(Counter(e for f in faces for e in f) == {e: 2 for e in t.all}, "incidence")
    bonds = [(1 << i, 1 << j) for f in faces for i, j in combinations(f, 2)]
    require(len(set(u | v for u, v in bonds)) == 2*n, "bond multiplicity")
    crystals = [state(t, a) for a in range(3)]
    require(F(n-2*q, n) == F(7, 9), n)
    for a, (psi, mark) in enumerate(crystals):
        require([mark in phi for phi, _ in crystals] == [a == b for b in range(3)], "rank")
        # Multiply by 4 sum S_i dot S_j in the computational basis, including
        # outputs outside the crystal support. Do not use the triangle shift.
        out = Counter()
        for w, amp in psi.items():
            diagonal = 0
            for u, v in bonds:
                if bool(w & u) != bool(w & v):
                    diagonal -= 1
                    out[w ^ u ^ v] += 2*amp
                else:
                    diagonal += 1
            out[w] += diagonal*amp
        require(all(not amp or w in psi for w, amp in out.items()), "leakage")
        # Eigenvector check only. No small-system ground-state claim.
        for h in (F(0), F(5, 2), F(3), F(13, 4)):
            energy = 4*n*(F(1, 2)-h/2-(3-h)/9)
            target = energy + 2*h*(n-2*q)
            require(all(out[w] == target*amp for w, amp in psi.items()), "field", h)
        # One amplitude sign error must spoil exactly two triangle rows per flip.
        rows = Counter()
        for f, face in enumerate(faces):
            mask = sum(1 << e for e in face)
            for w, amp in psi.items():
                inside = w & mask
                require(inside.bit_count() <= 1, "pair")
                if inside:
                    rows[f, w ^ inside] += amp
        require(not any(rows.values()), "triangle cancellation")
        for f, face in enumerate(faces):
            cut = mark & sum(1 << e for e in face)
            if cut:
                rows[f, mark ^ cut] -= 2*psi[mark]
        require(sum(bool(x) for x in rows.values()) == 2*q, "negative control")
    return 3*6**q


def seam(x, y):
    # Compare every retained bond with a directly cut infinite-lattice list.
    m, n = (3*(a//3+1) for a in (x, y))
    def planar(i, j):
        return [(i, j, 0), (i, j, 1), (i, j, 2)], [(i, j+1, 0), (i+1, j, 1), (i, j, 2)]
    def induced(padded):
        edges = Counter()
        for i, j in product(range(m) if padded else range(-1, x),
                            range(n) if padded else range(-1, y)):
            for tri in planar(i, j):
                if padded:
                    tri = [(r % m, s % n, k) for r, s, k in tri]
                keep = [(r, s, k) for r, s, k in tri if 0 <= r < x and 0 <= s < y]
                edges.update(tuple(sorted(pair)) for pair in combinations(keep, 2))
        return edges
    active = induced(True)
    require(active == induced(False), "seam", x, y)
    require(sum(active.values()) == 3*x*y+(x-1)*y+x*(y-1)+(x-1)*(y-1), "bonds")
    require(min(x, y)*(m*n-x*y) <= 15*x*y, "boundary")


if __name__ == "__main__":
    count = 0
    for basis in ((3, 3, 0), (3, 4, 1), (6, 2, 2), (3, 5, 2)):
        t = Torus(*basis)
        count += test_crystals(t)
        print(f"{basis}: {len(t.ends)} spins, {t.q} flips. Three independent crystals.")
    print(f"{count:,} amplitudes. Direct exchange action at four fields and sign controls passed.")
    for dims in product(range(1, 21), repeat=2):
        seam(*dims)
    print("400 open rectangles. All induced bond lists and boundary estimates agree.")
