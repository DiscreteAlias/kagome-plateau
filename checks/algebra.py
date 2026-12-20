#!/usr/bin/env python3
"""Independent finite attempts at refuting the cut and walk lemmas.
Sparse elimination is over F_p. A dimension sandwich then certifies equality
over the rationals for the particular cut cases that have been tested.
"""
from itertools import combinations, combinations_with_replacement
from math import comb
from collections import Counter
from functools import lru_cache

P = 1000003


def rank(rows):
    pivots = {}
    for row in rows:
        row = {x:v%P for x,v in row.items() if v%P}
        while row:
            x = min(row)
            t = row[x]
            if x not in pivots:
                f = pow(t,-1,P)
                pivots[x] = {k:v*f%P for k,v in row.items()}
                break
            for k,v in pivots[x].items():
                b = (row.get(k,0)-t*v)%P
                if b:
                    row[k] = b
                else:
                    row.pop(k,None)
    return len(pivots)


def distances(n, edges):
    D = [[0 if i==j else n+1 for j in range(n)] for i in range(n)]
    for i,j in edges:
        D[i][j] = D[j][i] = 1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                D[i][j] = min(D[i][j],D[i][k]+D[k][j])
    return D


@lru_cache(None)
def kernel_upper(m, deg, distances_D):
    # Symmetric tensor coordinates in the basis b_i-b_last. Impose the
    # vanishing of h simultaneous arguments b_i-b_j, h=distance+1.
    rows = []
    for (i,j),dist in zip(combinations(range(m),2),distances_D):
        h = dist+1
        if h > deg:
            continue
        for tail in combinations_with_replacement(range(m-1),deg-h):
            row = {}
            for k in range(0 if j!=m-1 else h,h+1):
                word = tuple(sorted(tail+(i,)*k+(j,)*(h-k)))
                row[word] = comb(h,k)*(-1)**(h-k)
            rows.append(row)
    return comb(m+deg-2,deg)-rank(rows)


def attainable(n,edges,m,maxdeg):
    # The distinguished set is {0,...,m-1}. Fix its last vertex
    # outside the cut to avoid complementary duplicates.
    cuts = []
    for mask in range(1,1<<n):
        if mask & (1<<(m-1)):
            continue
        form = tuple(i for i in range(m-1) if (mask>>i)&1)
        if not form:
            continue
        support = sum(1<<k for k,(u,v) in enumerate(edges)
                      if ((mask>>u)^(mask>>v))&1)
        cuts.append((support,form))
    rows = [[] for _ in range(maxdeg+1)]
    def extend(pos, used, product, deg):
        rows[deg].append(product)
        if deg == maxdeg:
            return
        for k in range(pos,len(cuts)):
            support, form = cuts[k]
            if used & support:
                continue
            new = Counter()
            for word,coeff in product.items():
                for j in form:
                    new[tuple(sorted(word+(j,)))] += coeff
            extend(k+1,used|support,new,deg+1)
    extend(0,0,{():1},0)
    return [rank(block) for block in rows]


def check_cuts():
    graphs = cases = nonzero = 0
    for n in range(2,6):
        pool = list(combinations(range(n),2))
        for mask in range(1<<len(pool)):
            edges = [e for k,e in enumerate(pool) if (mask>>k)&1]
            D = distances(n,edges)
            if max(D[0])>=n:
                continue
            graphs += 1
            # All labelings are traversed, so one D per cardinality suffices.
            for m in range(2,n+1):
                ds = tuple(D[i][j] for i,j in combinations(range(m),2))
                lower = attainable(n,edges,m,n+1)
                for degree in range(1,n+2):
                    upper = kernel_upper(m,degree,ds)
                    cases += 1
                    nonzero += int(upper>0)
                    if lower[degree] != upper:
                        raise ArithmeticError((n,edges,m,degree,lower[degree],upper))
    print(f'cut tests: {graphs} labeled connected graphs, {cases} comparisons, {nonzero} nonzero dimensions')


def check_walk():
    # Matrix of multiplication E^(k-h), divided by (k-h)!.
    @lru_cache(None)
    def inclusion(a,h,k):
        if h < 0:
            return 0
        return rank({sub:1 for sub in combinations(top,h)}
                    for top in combinations(range(a),k))
    checks = 0
    for a in range(1,10):
        for b in range(1,a+1):
            for k in range(b,a+1):
                if b+k <= a:
                    continue
                # Smaller image is a priori contained. Equal ranks give reverse inclusion mod P.
                if inclusion(a,b,k) != inclusion(a,b-1,k):
                    raise ArithmeticError((a,b,k))
                checks += 1
    print(f'walk tests: {checks} inclusions with nontrivial target degrees, lengths through 9')


if __name__ == '__main__':
    check_cuts()
    check_walk()
