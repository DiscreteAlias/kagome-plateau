#!/usr/bin/env python3
"""Exact finite controls for the physical quantum ambiguity argument.

Use the earlier independent coordinate model, never Lean output. The small
radii make enumeration possible. The dyadic constants are checked separately.
"""
from fractions import Fraction
from itertools import product

from color_check import Torus
from hnf_check import require


def passes(T, w, a, x):
    if T.hue[x] == a and len(T.star[x] & w) != 1:
        return False
    for e in range(3*x, 3*x + 3):
        i, j = T.ends[e]
        if e in w and a != T.hue[i] and a != T.hue[j]:
            return False
    return True


def matching(T, a, b, side):
    return frozenset(e for e, (i, j) in enumerate(T.ends)
                     if e % 3 == side and {T.hue[i], T.hue[j]} == {a, b})


def amplitude(w):
    # Gaussian integers on the full physical word, including its exterior.
    return (sum((e+1)**2 for e in w) % 23 - 11,
            sum((e+3)**3 for e in w) % 29 - 14)


def sq(z):
    return z[0]**2 + z[1]**2


def row2(w, x):
    # Twice the annihilation energy at an exterior empty on this face.
    triple = [amplitude(w | {3*x+k}) for k in range(3)]
    return sq(tuple(map(sum, zip(*triple))))


def enumerate_groups(basis):
    # Small t=8 controls for the grouping algebra, NOT the dyadic tail.
    T = Torus(*basis)
    d = T.dist([0])
    far = next(x for x in T.X if d[x] >= 7)
    near = [x for x in T.X if d[x] <= 4]
    roots = words = rows = 0
    for a, b in ((0, 1), (1, 2), (2, 0)):
        seen, labels = set(), set()
        for side, h in product(range(3), range(2)):
            base = matching(T, a, b, side)
            extra = [e for e in range(3*far, 3*far+3) if e not in base][h]
            w = base | {extra}
            require(len(w) == T.q + 1, "wrong sector")
            require(all(passes(T, w, c, x) for x in near for c in (a, b)), "inner")
            witness = [next(x for x in T.X if d[x] <= 16 and not passes(T, w, c, x))
                       for c in (a, b)]
            require(all(d[x] > 4 for x in witness), "failed interior")
            reserve, *free = sorted(e for e in w if d[e//3] <= 2)
            outside = w.difference(free)
            require(len(free) >= 1 and 2*len(free) >= len(free)+1, "reserve")
            n, lhs, rhs = len(free), 0, 0
            roots += 1
            # Multiply the group inequality by 2^n so all sums are integral.
            def realize(code):
                return outside.union(3*(e//3)+(e+k) % 3 for e, k in zip(free, code))

            require(realize((0,)*n) == w, "base")
            for code in product(range(3), repeat=n):
                u = realize(code)
                require(u not in seen and len(u) == len(w), "injectivity or count")
                seen.add(u)
                require(reserve in u and not passes(T, u, 3-a-b, reserve//3), "reserve lost")
                require(all(not passes(T, u, c, x) for c, x in zip((a,b), witness)), "leak")
                changes = sum(k != 0 for k in code)
                scale = 1 << (n-changes)
                lhs += (n-7*changes)*scale*sq(amplitude(u))
                words += 1
                for i, e in enumerate(free):
                    if code[i]:
                        continue
                    x, s = e//3, u - {e}
                    require((x,s) not in labels, "exterior charged twice")
                    labels.add((x,s))
                    require(all(3*x+k not in s for k in range(3)), "not an exterior")
                    triple = [amplitude(realize(code[:i]+(k,)+code[i+1:])) for k in range(3)]
                    require(sq(tuple(map(sum, zip(*triple)))) == row2(s, x), "wrong triple")
                    rhs += 3*scale*row2(s, x)
                    rows += 1
            require(lhs <= rhs, "weighted triangle inequality")
    print(f"{basis}  {roots} groups, {words} words, {rows} exterior rows.")


def annulus():
    # Two scales separated by 16. The erased central flip alone cannot
    # explain the earlier alert. A changed triangle at distance six can.
    T = Torus(132,132,0)
    d = T.dist([0])
    far = next(x for x in T.X if d[x] > 65)
    root = matching(T, 0, 1, 0) | {3*far+1}
    require(len(root) == T.q + 1 and 0 in root, "root")
    require(all(passes(T, root, c, x) for c in (0,1) for x in T.X if d[x] <= 64),
            "bad root")
    reserve, change = 3*T.pt(3,0), 3*T.pt(6,0)
    require({reserve,change} <= root and d[change//3] == 6, "test geometry")
    before = root - {0}
    after = (before - {change}) | {change+2}
    require(len(before) == len(after) and reserve in after, "lost reservation")

    def active(s,t):
        return any(not passes(T, s, 0, x) for x in T.X if t//4 < d[x] <= 3*t)

    require(active(before,128) and active(after,128), "current alert")
    require(not active(before,8) and active(after,8), "earlier alert")
    require(not passes(T, after, 0, change//3), "no witness")
    print(f"{9*T.q} spins, one extra flip. Erasing alone and one earlier change distinguished.")


def scales():
    # Units of 1/16. Four opportunities in each residue for 16 levels.
    largest = 0
    for mask in range(1 << 16):
        count = [0]*4
        total = 0
        for j in range(16):
            if mask & (1 << j):
                total += 16 >> count[j%4]
                count[j%4] += 1
        largest = max(total, largest)
    require(largest == 120, "incorrect discount")
    tau = 1 << 20
    radius = tau**5
    # Sum a geometric majorant to infinity with exact rationals.
    regular = Fraction(25, tau**62) / (1-Fraction(1,2**62))
    special = Fraction((6*radius+1)**2, tau**64)
    require(regular+special <= Fraction(3, 2**110), "leakage")
    require(9*Fraction(3, 2**110) < Fraction(1,2**100), "cover")
    require(36*16*(8+1)*9 == 46656 < 2**18, "budget")
    # A projection onto the specified spin alone destroys cancellation.
    require(sum((1,-1,0))**2 == 0 < sum((1,0,0))**2, "negative control")
    print("65,536 histories. Largest ticket sum 15/2. Exact leakage and energy constants passed.")


if __name__ == "__main__":
    enumerate_groups((12,12,0))
    enumerate_groups((15,12,3))
    annulus()
    scales()
