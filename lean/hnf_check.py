#!/usr/bin/env python3
"""Optional geometry stress test of the translated face count.
Build quotient vertices and triangles from integer periods. No Lean
outputs or physics-repository imports are used. All checks run offline.
"""
from collections import Counter
from itertools import product


def require(ok, *detail):
    if not ok:
        raise AssertionError(detail)


def periods():
    # Hermite basis (a,0), (c,b). Each period preserves x-y mod 3.
    for q in range(7, 25):
        for b in range(1, q+1):
            if q % b == 0:
                a = 3*q//b
                for c in range(b % 3, a, 3):
                    yield a, b, c


def stress():
    tested = eligible = sizes = embeds = 0
    short = [(i, j) for i, j in product(range(-4, 5), repeat=2)
             if 0 < max(abs(i), abs(j), abs(i+j)) <= 4]
    for a, b, c in periods():
        tested += 1

        def pt(x, y):
            k, j = divmod(y, b)
            return ((x-k*c) % a)*b+j

        if any(pt(i, j) == 0 for i, j in short):
            continue
        eligible += 1

        def triangles(i, j):
            s, r, u, v = pt(i, j), pt(i+1, j), pt(i, j+1), pt(i+1, j+1)
            return tuple(sorted((s, r, u))), tuple(sorted((v, r, u)))

        host = list(product(range(a), range(b)))
        board = {t for i, j in host for t in triangles(i, j)}
        require(len(board) == 2*a*b, "collapsed face", a, b, c)
        for m, n in product(range(1, 5), repeat=2):
            verts = {pt(i, j) for i in range(m+1) for j in range(n+1)}
            if len(verts) < (m+1)*(n+1):
                require(m+n >= 5, "unexpected wrap", a, b, c, m, n)
                continue
            sizes += 1
            freq = Counter()
            for x, y in host:
                image = {t for i in range(m) for j in range(n) for t in triangles(x+i, y+j)}
                require(len(image) == 2*m*n, "lost face", a, b, c, x, y, m, n)
                freq.update(image)
                embeds += 1
            require(set(freq) == board and set(freq.values()) == {m*n},
                    "overlap", a, b, c, m, n)
    print(f"q = 7..24. {tested} color-preserving period labels, {eligible} with s >= 5.")
    print(f"Sides 1..4. {sizes} embedded label/size pairs, {embeds} individual placements.")
    print("PASS  Each host triangle occurs exactly mn times in every translation family.")


if __name__ == "__main__":
    stress()

