"""Rebuild the short-range budgets of Appendix A without using its lists.

Only the standard library. No import from the other enumeration programs.
The optional CSV uses a separate output location and never overwrites a file.
"""
from argparse import ArgumentParser
from collections import Counter, deque
import csv
from math import gcd
from pathlib import Path


def norm(x, y):
    return max(abs(x), abs(y), abs(x+y))


def lattices(q):
    for a in range(1, 3*q+1):
        b, rest = divmod(3*q, a)
        if rest or a % 3:
            continue
        for c in range(a):
            if (c-b) % 3 == 0:
                yield a, b, c


def directions(a, b, c):
    # One half of the hexagon in ambient coordinates. A lattice vector
    # i*(a,0)+j*(c,b) is primitive iff gcd(i,j)=1.
    M = a*b
    for y in range(0, M+1, b):
        for x in range(1 if y == 0 else -M, M-y+1):
            i, rem = divmod(x-(y//b)*c, a)
            if not rem and gcd(i, y//b) == 1:
                yield norm(x, y), bool(x*y*(x+y))


def diameter(a, b, c):
    queue = deque([(0, 0)])
    distances = {(0, 0): 0}
    while queue:
        x, y = queue.popleft()
        for i, j in ((0,1), (0,-1), (1,0), (-1,0), (-1,1), (1,-1)):
            t, v = divmod(y+j, b)
            cell = ((x+i-t*c) % a, v)
            if cell not in distances:
                distances[cell] = distances[(x, y)] + 1
                queue.append(cell)
    if len(distances) != a*b:
        raise ArithmeticError("bad quotient")
    return max(distances.values())


def solve():
    totals = Counter()
    data = []
    for q in range(7, 25):
        for a, b, c in lattices(q):
            lines = sorted(directions(a, b, c))
            if lines[0][0] < 5:
                continue
            totals["lattices"] += 1
            for r in range(q+2):
                n = q+1-r
                # First pass only uses unconditional or nonaxial degree caps.
                cost = sum(max(0, r-A+2*int(n>0 and oblique)) for A, oblique in lines)
                if cost > r:
                    continue
                totals["first"] += 1
                if 4*n <= q:
                    raise ArithmeticError(("unresolved prerequisite", q,a,b,c,r))
                for d in range(n-1):
                    if 2*d > r-1:
                        continue
                    ell = n-d
                    m = q-ell
                    totals["area"] += 1
                    penalty = 2 if d else 0
                    loss = sum(r-min(r, A-2, (3*m-penalty)*A//(3*q)) for A, _ in lines)
                    if loss > r:
                        continue
                    D = diameter(a,b,c)
                    passes = d <= (ell-1)*(D-2)
                    data.append((q,a,b,c,r,d,ell,m,loss,D,int(passes)))
    return totals, data


def main():
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--csv", type=Path, help="create a CSV of all rows reaching the diameter test")
    option = arg.parse_args()
    totals, data = solve()
    for key in ("lattices", "first", "area"):
        print(f"{key} = {totals[key]}")
    print("q,a,b,c,r,d,ell,m,loss,diameter,passes")
    for row in data:
        print(",".join(map(str,row)))
    if option.csv:
        with option.csv.open("x", encoding="utf-8", newline="") as stream:
            out = csv.writer(stream, lineterminator="\n")
            out.writerow("q a b c r d ell m loss diameter passes".split())
            out.writerows(data)
    if not data or any(row[-1] for row in data):
        raise ArithmeticError("unexpected diameter cases")
    print("All rows reaching the diameter test were excluded.")


if __name__ == "__main__":
    main()
