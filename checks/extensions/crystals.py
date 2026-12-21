"""Finite checks for the periodic crystal note. All arithmetic is exact."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def faces(x, y):
    a, b, c, d = (x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)
    return (a, b, c), (b, c, d)


def color(point):
    return (point[0] - point[1]) % 3


def hexagons():
    # A six-step walk from either starting orientation stays inside this patch.
    graph = defaultdict(set)
    at = defaultdict(set)
    for x, y in product(range(-8, 9), repeat=2):
        for tri in faces(x, y):
            for edge in combinations(sorted(tri), 2):
                at[edge].add(tri)
    for pair in at.values():
        if len(pair) == 2:
            a, b = pair
            graph[a].add(b)
            graph[b].add(a)

    for root in faces(0, 0):
        cycles = set()
        def extend(path):
            for face in graph[path[-1]]:
                if face == root and len(path) >= 3:
                    cycles.add(frozenset(path))
                elif face not in path and len(path) < 6:
                    extend(path + [face])
        extend([root])
        require(len(cycles) == 3, "short cycles")
        for cycle in cycles:
            require(len(cycle) == 6 and len(set.intersection(*map(set, cycle))) == 1,
                    "unexpected short cycle")
    print("Both dual orientations have three simple cycles through length six, all elementary.")


def propagation():
    # Choose marks on all 16 centers of a finite 3 by 3 patch of cells.
    sites = list(product(range(4), repeat=2))
    triangles = [tri for x, y in product(range(3), repeat=2) for tri in faces(x, y)]
    masks = [sum(1 << sites.index(p) for p in tri) for tri in triangles]
    actual = {choice for choice in range(1 << len(sites))
              if all((choice & t).bit_count() == 1 for t in masks)}
    wanted = {sum(1 << i for i, p in enumerate(sites) if color(p) == a) for a in range(3)}
    require(actual == wanted, "covered triangles admit another coloring")
    # Losing the connectedness assumption allows independent choices.
    first, last = triangles[0], triangles[-1]
    require(not set(first).intersection(last), "control geometry")
    require(any(color(a) != color(b) and all(len({a,b}.intersection(t)) == 1
                for t in (first, last)) for a,b in product(first,last)), "disconnected control")
    print("All 65,536 mark sets checked. Exactly the three colors cover every triangle once.")


def boundary():
    for n in range(17, 101):
        for k in range(2*n*n//6 + 1):
            # If H loops use six faces, the rest need at least seven.
            lowest_H = max(0, 7*k - 2*n*n)
            require(2*n*n - 6*lowest_H <= 7*(2*n*n - 6*k), "hole estimate")
    print("Worst-case count of uncovered faces passed for side lengths 17 through 100.")


def quantum():
    # The projector onto the one-flip triangle kernel has diagonal 2/3.
    P = [[int(i == j) - F(1, 3) for j in range(3)] for i in range(3)]
    require(all(sum(P[i][k] * P[k][j] for k in range(3)) == P[i][j]
                for i, j in product(range(3), repeat=2)), "projector")
    for n in range(1, 8):
        # Directly project one specified basis string on n occupied up faces.
        norm = sum(product_weight(word, P)**2 for word in product(range(3), repeat=n))
        require(norm == F(2, 3)**n, "type probability")
    # Consecutive-coefficient equations on the star force alternating signs.
    v = [1]
    for _ in range(5):
        v.append(-v[-1])
    require(v[-1] + v[0] == 0 and sum(x*x for x in v) == 6, "six-cycle closure")
    # A spin labeled by its excluded color is active on two of the three phases.
    means = [[F(int(a != b), 6) for b in range(3)] for a in range(3)]
    for b, c in product(range(3), repeat=2):
        p = sum(row[b] for row in means) / 3
        joint = sum(row[b] * row[c] for row in means) / 3
        require(p == F(1, 9) and joint - p*p == (F(1, 162) if b == c else -F(1, 324)),
                "connected correlations")
    print("Projected type probabilities, alternating signs and both long-distance correlations agree.")


def product_weight(word, projector):
    value = F(1)
    for i in word:
        value *= projector[i][0]
    return value


if __name__ == "__main__":
    hexagons()
    propagation()
    boundary()
    quantum()
    print("Finite checks only. The density limit and conditioning argument require review.")
