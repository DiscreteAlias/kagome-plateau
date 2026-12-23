"""Check the frozen spins on page 3 by distances in doubled midpoint coordinates.

This standalone test uses no input vectors or code from the energy calculation.
It tests the exact tiling on L = 12, 18, ..., 72. The general proof uses the
two elementary triangles incident to a frozen spin.
"""
from collections import Counter
from itertools import product

STEPS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
CENTERS = ((0, 0), (1, 1), (-1, 2), (0, 3))
BRIDGES = ((1, 1), (-1, 2), (1, 4), (0, 3), (-1, 5))
CLUSTER = tuple((2*x+i, 2*y+j) for x, y in CENTERS for i, j in STEPS) + BRIDGES


def check(side):
    period = 2*side
    # Kagome sites are the doubled midpoints, excluding even-even vertices.
    sites = {(x, y) for x, y in product(range(period), repeat=2) if x%2 or y%2}
    anchors = [(x, y) for x, y in product(range(0, side, 2), repeat=2) if (x-y)%3 == 0]
    owner = {}
    for x, y in anchors:
        for i, j in CLUSTER:
            p = ((2*x+i)%period, (2*y+j)%period)
            if p not in sites or p in owner:
                raise ValueError('bad tiling')
            owner[p] = (x, y)
    if 12*len(anchors) != side**2:
        raise ValueError('missing centers')
    frozen = sites - owner.keys()
    touches = Counter()
    for x, y in sites:
        p = (x, y)
        near = {((x+i)%period, (y+j)%period) for i, j in STEPS} & sites
        if len(near) != 4:
            raise ValueError('wrong degree')
        if p in owner:
            if any(q in owner and owner[p] != owner[q] for q in near):
                raise ValueError('active bond across factors')
        else:
            group = Counter(owner[q] for q in near)
            if sorted(group.values()) != [2, 2]:
                raise ValueError('shared frozen site does not split two plus two')
            touches.update(group.keys())
            if side == 12 and p == (3, 3):
                if group != Counter({(0, 0): 2, (2, 2): 2}):
                    raise ValueError('wrong incident clusters for the explicit example')
                print('L=12  midpoint of (1,2)--(2,1): 2 bonds to A and 2 to A+2u')
    if (side == 12 and (3, 3) not in frozen) or any(touches[a] != 14 for a in anchors):
        raise ValueError('wrong frozen neighbors')
    return len(frozen)


if __name__ == '__main__':
    count = sum(check(L) for L in range(12, 73, 6))
    if count != 13629:
        raise ValueError('wrong total')
    print('PASS  13,629 shared frozen spins on 11 tori, L=12,18,...,72.')
    print('Each has four incident bonds, two to each cluster. No active bond joins clusters.')
