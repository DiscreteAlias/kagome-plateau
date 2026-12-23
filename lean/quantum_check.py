#!/usr/bin/env python3
"""Small-radius finite controls for grouping, row accounting and scale weights.
Uses t=8 only to keep enumeration cheap. This is below the Lean hypotheses.
"""
from itertools import product
from fractions import Fraction as F
from color_check import Torus
from hnf_check import require


def groups(t):
    d = t.dist([0])
    far = sorted(e for e in t.all if d[e//3] >= 7)
    ng = nw = nr = 0
    for a in range(3):
        b = (a+1) % 3
        used, rows = set(), set()
        for side in range(3):
            base = {e for e, (i, j) in enumerate(t.ends)
                    if e % 3 == side and {t.hue[i], t.hue[j]} == {a, b}}
            require(len(base) == t.q, "filling")
            for extra in [e for e in far if e not in base][:2]:
                w = base | {extra}
                for x in t.X:
                    if d[x] <= 4 and t.hue[x] in (a, b):
                        require(len(t.star[x] & w) == 1, "inner pass")
                reserve, *free = sorted(e for e in w if d[e//3] <= 2)
                fixed = w.difference(free)
                ng += 1
                for c in product(range(3), repeat=len(free)):
                    ed = [3*(e//3)+(e+k) % 3 for e, k in zip(free, c)]
                    word = frozenset(fixed.union(ed))
                    require(len(word) == t.q+1 and reserve in word, "reserved spin")
                    require(word not in used, "group collision")
                    used.add(word)
                    require((word == w) == (not any(c)), "target")
                    for i, e in enumerate(ed):
                        if c[i]:
                            continue
                        s = word - {e}
                        z = e//3
                        require((z, s) not in rows, "row collision")
                        rows.add((z, s))
                        require(not any(3*z+j in s for j in range(3)), "exterior")
        nw += len(used)
        nr += len(rows)
    return ng, nw, nr


def ticket_control():
    # Use units of 1/8. Each residue has at most four possible alerts.
    top = 0
    for mask in range(1 << 16):
        earlier = [0]*4
        cost = 0
        for j in range(16):
            if (mask >> j) & 1:
                cost += 8 >> earlier[j % 4]
                earlier[j % 4] += 1
        top = max(cost, top)
        require(cost <= 8*8, "overspend")
    require(F(top, 8) == F(15, 2), "maximum")
    require(9*(8+1)*36*16 == 46656 < 2**18, "energy")
    require(F(27, 2**110) < F(1, 2**100), "leakage")
    for j in range(128):
        t = 2**(20+j)
        require((4*t+1)**2 * 2**(110+j) <= t**64, "tail", j)
    require((6*2**100+1)**2 * 2**110 <= (2**20)**64, "extra scale")


if __name__ == "__main__":
    runs = [groups(Torus(*basis)) for basis in ((12, 12, 0), (15, 12, 3))]
    print("Toy scale. {:,} groups, {:,} words, {:,} exterior rows.".format(
        *(sum(counts) for counts in zip(*runs))))
    ticket_control()
    print("65,536 alert masks. Maximum 15/2. Energy and leakage constants passed.")
