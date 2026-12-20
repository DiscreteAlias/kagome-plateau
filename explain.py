#!/usr/bin/env python3
"""Recompute one row of Appendix B in small, inspectable steps.

Use only the lattice and the trial degrees r,d from the input. Compute
distance by minimizing over displacements, independently of the two graph
searches. This reader checks rows. It does not establish completeness.
"""
import argparse
import csv
from math import gcd
from pathlib import Path

TRACE = Path(__file__).resolve().parent / "records" / "trace.csv"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def geometry(a, b, c):
    """Hermite basis (a,0), (c,b). Keep equal lengths on distinct lines."""
    size = a * b
    distances = {}
    periods = []
    # Each shortest path in a connected graph on size vertices has
    # length at most size-1. Its lifted displacement lies in this box.
    for y in range(-size, size + 1):
        j, ry = divmod(y, b)
        for x in range(-size, size + 1):
            length = max(abs(x), abs(y), abs(x + y))
            if length > size:
                continue
            i, rx = divmod(x - j * c, a)
            distances[rx, ry] = min(length, distances.get((rx, ry), size))
            if rx == ry == 0 and (y > 0 or (y == 0 and x > 0)) and gcd(i, j) == 1:
                periods.append((length, x, y))
    require(len(distances) == size, "quotient is incomplete")
    return max(distances.values()), sorted(periods)


def check_row(row, verbose=True):
    a, b, c, r, d = (int(row[k]) for k in ("a", "b", "c", "r", "d"))
    require(a > c >= 0 and b > 0 and a % 3 == (c - b) % 3 == 0, "bad Hermite basis")
    size = a * b
    q = size // 3
    require(7 <= q <= 127, "outside the finite calculation")
    n = q + 1 - r
    ell, m = n - d, r + d - 1
    diameter, lines = geometry(a, b, c)
    s, t = lines[0][0], lines[1][0]
    require(s >= 5 and 3 * (s + t) > 2 * q, "outside the shortlist")
    require(1 <= r <= s + t and d >= 0 and ell >= 2 and ell + 3 * d <= q, "area")
    require(r * q <= m * (s + t) and diameter > 2, "two periods or diameter")
    require(all(L >= r + 2 or x*y*(x+y) or 2*n*L > size for L, x, y in lines),
            "uncovered axial exception")
    # Eq. (38). A tree can pay at most diameter-2 between components.
    components = 1 - (-d // (diameter - 2))
    B = max(0, components - ell // 3)
    losses = [0, 0, 0]
    details = []
    for length, x, y in lines:
        axial = x * y * (x + y) == 0
        # Eq. (39). Compare the three successive permissible upper bounds.
        deductions = (0, B * length, max(B * length, int(not axial)))
        caps = [min(r, length - 2, (3*m*length - u) // size) for u in deductions]
        for k, cap in enumerate(caps):
            losses[k] += r - cap
        if caps[-1] < r:
            details.append((x, y, length, axial, caps))

    require(losses[0] <= r, "failed the first translated-path bound")
    possible = components <= ell
    after = possible and losses[1] <= r
    final = possible and losses[2] <= r
    expected = dict(q=q, n=n, ell=ell, diameter=diameter, component_lb=components,
                    B_star=B, first_three_lengths=" ".join(str(L) for L, _, _ in lines[:3]),
                    post_component=int(after), post_strict=int(final))
    for key, value in expected.items():
        require(row[key] == str(value), f"{key} recorded {row[key]}, computed {value}")
    require(not final, "unexcluded candidate")
    if verbose:
        print(f"Basis ({a},0), ({c},{b})   N={9*q}   q={q}   k={q+1}")
        print(f"r={r}   n={n}   d={d}   ell={ell}   m={m}   diameter={diameter}")
        print(f"At least {components} components among {ell} marks. B_star={B}.")
        if not possible:
            print("Excluded. The component lower bound exceeds the number of marks.")
        else:
            print("Only lines with a nonzero final deficit are shown.")
            print("Period       length   axial   cap before   cap after   final deficit")
            for x, y, L, axis, cap in details:
                label = f"({x},{y})"
                print(f"{label:<12} {L:>6}   {('yes' if axis else 'no'):>5}   "
                      f"{cap[1]:>10}   {cap[2]:>9}   {r-cap[2]:>13}")
            print(f"Total deficit before strictness = {losses[1]}. Budget = {r}.")
            stage = "strict" if after else "component"
            print(f"Excluded at the {stage} test. Deficit {losses[2]} > {r} after strictness.")
    return after


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--row", type=int, default=6, help="one-based data row, default 6")
    mode.add_argument("--all", action="store_true", help="check all rows and summarize")
    parser.add_argument("--trace", type=Path, default=TRACE, help="use another trace CSV")
    args = parser.parse_args()
    with args.trace.open(newline="", encoding="utf-8") as file:
        rows = list(csv.DictReader(file))
    if not args.all:
        if not 1 <= args.row <= len(rows):
            parser.error(f"--row must be between 1 and {len(rows)}")
        check_row(rows[args.row - 1])
        return
    require(len(rows) == 70, "expected 70 rows")
    seen = set()
    last = []
    for number, row in enumerate(rows, start=1):
        key = tuple(int(row[k]) for k in ("a", "b", "c", "r", "d"))
        require(key not in seen, f"repeated case at row {number}")
        seen.add(key)
        if check_row(row, verbose=False):
            last.append(number)
    require(len(last) == 7, "expected seven cases reaching strictness")
    print(f"Recomputed {len(rows)} rows. Strictness needed for rows {last}. No survivors.")


if __name__ == "__main__":
    main()
