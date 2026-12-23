#!/usr/bin/env python3
"""Finite controls for the physical support theorem. Standard library only.

Each spin is a bit. All energies in this file are multiplied by four with
J = 1. The matrix columns start with Pauli exchange and the actual field.
The route search uses no matrix information. Nullspaces use rational row
reduction, so the supports are also exact over the complex numbers.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product


def require(test, msg):
    if not test:
        raise AssertionError(msg)


def bits(word):
    while word:
        b = word & -word
        yield b
        word ^= b


def rectangle(m, n):
    # Create both triangles from vertex triples. Identify a shared spin
    # by its two endpoints, ignoring the direction of the side.
    edges = {}
    triangles = []
    for i, j in product(range(m), range(n)):
        u, v = (i+1, j), (i, j+1)
        for third in ((i, j), (i+1, j+1)):
            f = 0
            for side in combinations((u, v, third), 2):
                f |= edges.setdefault(tuple(sorted(side)), 1 << len(edges))
            triangles.append(f)
    sites = (1 << len(edges)) - 1
    rim = sum(e for e in bits(sites) if sum(bool(f & e) for f in triangles) == 1)
    require(len(edges) == 3*m*n + m + n and rim.bit_count() == 2*(m+n), "site count")
    return sites, triangles, rim


def pauli_column(word, sites, triangles, uniform):
    """A column of raw 4H. sigma_y has phase +i on up and -i on down."""
    col = defaultdict(int)
    z = {e: (-1 if word & e else 1) for e in bits(sites)}
    for f in triangles:
        for a, b in combinations(bits(f), 2):
            col[word] += z[a]*z[b]                     # ZZ
            col[word ^ a ^ b] += 1 - z[a]*z[b]         # XX + YY
        if not uniform:
            col[word] -= 3 * sum(z[e] for e in bits(f))
    if uniform:
        col[word] -= 6 * sum(z.values())
    return {k: v for k, v in col.items() if v}


def square_column(word, triangles):
    """4K from Q followed by its adjoint and the three number pairs."""
    col = defaultdict(int)
    for face in triangles:
        down = word & face
        for e in bits(down):
            previous = word ^ e
            for d in bits(face & ~previous):
                col[previous | d] += 2
        r = down.bit_count()
        col[word] += 4 * (r*(r-1)//2)
    return col


def shifted(word, sites, triangles, uniform):
    col = pauli_column(word, sites, triangles, uniform)
    reference = 3*len(triangles) - 6*sites.bit_count() if uniform else -6*len(triangles)
    col[word] = col.get(word, 0) - reference
    return {k: v for k, v in col.items() if v}


def check_columns(sites, triangles, rim):
    for word in range(sites+1):
        col = square_column(word, triangles)
        for uniform in (False, True):
            if uniform:
                col[word] += 6*(word & rim).bit_count()
            actual = shifted(word, sites, triangles, uniform)
            require(actual == {k: v for k, v in col.items() if v},
                    ("matrix mismatch", word, uniform))
            require(all(t.bit_count() == word.bit_count() for t in actual), "sector changed")


def route_words(sites, triangles, forbidden):
    """Each visited face has two selected sides. Split the selected edges
    into components, then mark exactly one spin on every component."""
    possible = set()
    incident = {e: [f for f in triangles if e & f] for e in bits(sites)}
    for used in range(sites+1):
        if used & forbidden or any((used & f).bit_count() not in (0, 2) for f in triangles):
            continue
        left = used
        parts = []
        while left:
            waiting = left & -left
            seen = 0
            while waiting:
                e = waiting & -waiting
                seen |= e
                for f in incident[e]:
                    waiting |= used & f
                waiting &= ~seen
            parts.append(tuple(bits(seen)))
            left &= ~seen
        possible.update(map(sum, product(*parts)))
    return possible


def add_multiple(row, pivot, c):
    for j, v in pivot.items():
        y = row.get(j, 0) + c*v
        if y:
            row[j] = y
        else:
            row.pop(j, None)


def kernel_support(columns, rows):
    """Echelon form, followed by solving for each pivot as a linear
    combination of the free entries. A variable is supported precisely
    when its linear combination has a nonzero coefficient."""
    pivots = {}
    for raw in rows:
        row = {j: Fraction(v) for j, v in raw.items() if v}
        while row:
            i = min(row)
            if i not in pivots:
                pivots[i] = {j: v / row[i] for j, v in row.items()}
                break
            add_multiple(row, pivots[i], -row[i])
    solutions = {i: {i: Fraction(1)} for i in columns if i not in pivots}
    dimension = len(solutions)
    for i in sorted(pivots, reverse=True):
        answer = {}
        for j, v in pivots[i].items():
            if i != j:
                add_multiple(answer, solutions[j], -v)
        solutions[i] = answer
    require(set(solutions) == set(columns), "bad column index")
    return dimension, {i for i, sol in solutions.items() if sol}


def matrix_kernel(sector, sites, triangles, uniform):
    rows = defaultdict(dict)
    for w in sector:
        for t, v in shifted(w, sites, triangles, uniform).items():
            rows[t][w] = v
    return kernel_support(sector, rows.values())


def row_kernel(sector, triangles, forbidden, prefilter):
    # In the Gram calculation each occupied pair gives a positive
    # diagonal penalty, so its column can be removed. The independent
    # raising-only calculation on the small sectors omits this step.
    cols = [w for w in sector if not (w & forbidden) and
            (not prefilter or all((w & f).bit_count() <= 1 for f in triangles))]
    rows = defaultdict(dict)
    for w in cols:
        for f in triangles:
            for e in bits(w & f):
                rows[f, w ^ e][w] = 1
    return kernel_support(cols, rows.values())


def check(m, n):
    sites, triangles, rim = rectangle(m, n)
    N = sites.bit_count()
    check_columns(sites, triangles, rim)
    print(f"{m} x {n} cells, {N} spins. All {2*(sites+1):,} shifted Pauli columns agree.")
    sectors = [[] for _ in range(N+1)]
    for w in range(sites+1):
        sectors[w.bit_count()].append(w)
    interior = sites & ~rim
    for label, blocked in (("face field", 0), ("uniform", rim),
                           ("one interior site fixed up", interior & -interior)):
        routes = route_words(sites, triangles, blocked)
        dims = []
        counts = []
        for k, sector in enumerate(sectors):
            result = row_kernel(sector, triangles, blocked, True)
            dim, support = result
            expected = {w for w in routes if w.bit_count() == k}
            require(support == expected, ("route support", m, n, label, k, support ^ expected))
            if N <= 9 or k <= 2:
                require(result == row_kernel(sector, triangles, blocked, False),
                        ("raising-only mismatch", label, k))
                if label != "one interior site fixed up":
                    require(result == matrix_kernel(sector, sites, triangles, label == "uniform"),
                            ("direct kernel mismatch", label, k))
            dims.append(dim)
            counts.append(len(support))
        print(f"  {label:<27} dimensions {dims}  supported {counts}")
        if (m, n) == (1, 1):
            if label == "face field":
                require(all(e in routes for e in bits(rim)), "rim path missing")
                require(interior in routes, "middle path missing")
            if label == "uniform":
                require(routes == {0}, "single cell cannot contain a cycle")
        if (m, n) == (2, 2) and label == "uniform":
            require(dims[1] == 1 and counts[1] == 6, "central hexagon")


if __name__ == "__main__":
    for shape in ((1, 1), (1, 2), (2, 2)):
        check(*shape)
    print("PASS  All sectors checked by Gram rows and route enumeration.")
    print("Direct matrix and raising-only checks cover all sectors through 9 spins and k <= 2 at 16 spins.")
    print("Finite comparisons supplement the general Lean theorems.")
