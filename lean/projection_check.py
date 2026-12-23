#!/usr/bin/env python3
"""Small exact controls. No Lean outputs or numerical eigensolver as input.

Import the independent Pauli columns and route search from spin_check.
Build the row-space projector by rational Gram-Schmidt, then certify a gap
interval with exact Schur complements in every flip-number sector.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from spin_check import bits, rectangle, require, route_words, shifted


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def mul(a, b):
    bt = list(zip(*b))
    return [[dot(row, col) for col in bt] for row in a]


def sub(a, b, scale=1):
    return [[x-scale*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def diagonal(entries):
    return [[x if i == j else Q(0) for j in range(len(entries))]
            for i, x in enumerate(entries)]


def row_projection(rows):
    basis = []
    for row in rows:
        r = list(row)
        for b in basis:
            a = dot(r, b) / dot(b, b)
            r = [x-a*y for x, y in zip(r, b)]
        if any(r):
            basis.append(r)
    result = diagonal([Q(0)]*len(rows))
    for b in basis:
        a = dot(b, b)
        for i, x in enumerate(b):
            for j, y in enumerate(b):
                result[i][j] += x*y/a
    return result, len(basis)


def psd(a):
    """Zero pivots of a positive semidefinite matrix must have zero rows."""
    a = [r[:] for r in a]
    for k, row in enumerate(a):
        p = row[k]
        if p < 0 or (not p and any(row[k+1:])):
            return False
        if p:
            for j in range(k+1, len(a)):
                f = a[j][k] / p
                for i in range(k+1, len(a)):
                    a[j][i] -= f * row[i]
    return True


def local():
    sites, faces, _ = rectangle(1, 1)
    good = route_words(sites, faces, 0)
    require(len(good) == 10, "support size")
    columns = [shifted(w, sites, faces, False) for w in range(sites+1)]
    blocks = []
    for k in range(6):
        words = [w for w in range(sites+1) if w.bit_count() == k]
        n = len(words)
        a = [[Q(columns[w].get(v, 0), 4) for w in words] for v in words]
        require(a == list(map(list, zip(*a))) and psd(a), "local Gram check")
        r, rank = row_projection(a)
        p = sub(diagonal([Q(1)]*n), r)
        require(mul(p, p) == p and mul(a, p) == diagonal([0]*n), "projection")
        require(sum(p[j][j] for j in range(n)) == n-rank, "dimension")
        d = diagonal([Q(w not in good) for w in words])
        require(all(bool(p[j][j]) == (w in good) for j, w in enumerate(words)), "routes")
        require(psd(sub(r, d)), "D <= I-P")
        blocks.append((words, a, r, d))

    def holds(g):
        return all(psd(sub(a, r, g)) for _, a, r, _ in blocks)

    scale = 65536
    lo, hi = 0, 8*scale
    require(holds(Q(lo)) and not holds(Q(hi, scale)), "initial gap bracket")
    while hi-lo > 1:
        mid = (lo+hi)//2
        if holds(Q(mid, scale)):
            lo = mid
        else:
            hi = mid
    g = Q(lo, scale)
    require(g > 0 and holds(g) and not holds(Q(hi, scale)), "final gap bracket")
    require(not psd(sub(blocks[1][3], blocks[1][2])), "strict D < I-P witness")
    print("1 x 1, 5 spins. Exact projections in all six sectors, 10 of 32 words allowed.")
    print(f"First positive eigenvalue in [{lo}/{scale}, {hi}/{scale}) in units of J.")
    print("D <= I-P verified. Reversing the order fails in the one-flip sector.")
    return sites, faces, columns, blocks, g


def embedded():
    sites, faces, columns, blocks, g = local()
    # Map the five patch spins to nonconsecutive positions in a seven-spin host.
    positions = (6, 0, 3, 5, 2)
    def embed(w):
        return sum(1 << p for j, p in enumerate(positions) if w >> j & 1)
    host, ext = 127, [0, 2, 16, 18]
    images = [embed(f) for f in faces]
    split = {embed(w) | t: (w, t) for w in range(sites+1) for t in ext}
    require(set(split) == set(range(128)), "partition")
    operator = {}
    for y, (w, t) in split.items():
        col = shifted(y, host, images, False)
        operator[y] = col
        require(col == {embed(v) | t: z for v, z in columns[w].items()}, "spectator changed")
    # Gaussian integer amplitudes as two real components. Four independent
    # exterior slices in one total sector. At least two different local flip
    # counts with nonzero weight rule out a product state.
    psi = {w: ((13*w+1) % 11 - 5, (7*w+2) % 13 - 6)
           for w in split if w.bit_count() == 2}
    local_counts = {split[w][0].bit_count() for w in psi if any(psi[w])}
    require(local_counts == {0, 1, 2}, "entanglement control")
    mass = sum(dot(x, x) for x in psi.values())
    raw = sum(Q(z, 4)*dot(psi[y], psi[x]) for x in psi for y, z in operator[x].items())
    energy = residual = bad = Q(0)
    for t in ext:
        words, a, r, d = blocks[2-t.bit_count()]
        for axis in (0, 1):
            v = [psi[embed(w) | t][axis] for w in words]
            energy += dot(v, [dot(row, v) for row in a])
            residual += dot(v, [dot(row, v) for row in r])
            bad += dot(v, [dot(row, v) for row in d])
    require(raw == energy and 0 < bad < residual < mass and g*residual <= raw,
            "global versus sliced inequality")
    print("All 128 embedded Pauli columns agree for two spectator spins.")
    print(f"Entangled two-flip state. Failure {bad/mass}, residual {residual/mass}, "
          f"energy/J {raw/mass}.")


def translations():
    # Cyclic triangular quotients, u = 1 and v = 5. Build unordered bonds
    # and faces from actual endpoints. There is no spin-species encoding.
    for order in (21, 24):
        def face(x, b):
            vertices = ((x+1) % order, (x+5) % order, (x+6*b) % order)
            return frozenset(frozenset(pair) for pair in combinations(vertices, 2))
        host = {face(x, b) for x, b in product(range(order), range(2))}
        require(len(host) == 2*order, "collapsed faces")
        incident = Counter(e for f in host for e in f)
        bonds = Counter(frozenset(p) for f in host for p in combinations(f, 2))
        require(len(incident) == 3*order and set(incident.values()) == {2}, "field")
        require(len(bonds) == 6*order and set(bonds.values()) == {1}, "exchange")
        accepted, rejected = 0, 0
        for m, n in product(range(1, 6), repeat=2):
            if len({(i+5*j) % order for i in range(m+1) for j in range(n+1)}) < (m+1)*(n+1):
                rejected += 1
                continue
            counts = Counter()
            for x in range(order):
                patch = {face((x+i+5*j) % order, b)
                         for i, j, b in product(range(m), range(n), range(2))}
                require(patch <= host and len(patch) == 2*m*n, "bad placement")
                require(len(set.union(*(set(f) for f in patch))) == 3*m*n+m+n, "lost rim")
                counts.update(patch)
            require(set(counts) == host and set(counts.values()) == {m*n}, "multiplicity")
            accepted += 1
        require(accepted and rejected, "wrapping controls")
        print(f"{3*order} spins. Exact mn overlap for {accepted} embedded sizes, "
              f"{rejected} noninjective sizes excluded.")


if __name__ == "__main__":
    embedded()
    translations()
    print("PASS  Exact finite projection, failure and overlap checks.")

