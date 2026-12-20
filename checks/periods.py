#!/usr/bin/env python3
"""Independent finite check using Python integers and the standard library.
Coordinates are in the index-three color lattice. No files or old code are read.
Appendices A and B give the necessary inequalities. Supply a filename as
the only argument to write one CSV row per case passing the first path cap.
"""
from collections import Counter
from math import gcd
import csv
import sys


def norm(x, y):
    return max(abs(x), abs(y), abs(x+y))


def vectors(a, b, c):
    # Basis columns in color coordinates are (a,0), (b,c).
    # X=(x-y)/3, Y=(x+2y)/3. A bound M for the norm implies |X|,|Y|<=M.
    M = 3*a*c
    for j in range(M//c + 1):
        Y = j*c
        for i in range((-M-b*j)//a, (M-b*j)//a+1):
            if (j == 0 and i <= 0) or gcd(i, j) != 1:
                continue
            X = i*a+j*b
            x, y = 2*X+Y, Y-X
            length = norm(x, y)
            if length <= M:
                yield length, (x*y*(x+y) == 0), x, y


def diameter(a, b, c):
    # Image of the two determinants modulo M. Its kernel is precisely Lambda.
    M = 3*a*c
    u, v = (2*a, -a), (2*b+c, c-b)
    def image(x, y):
        return ((u[0]*y-u[1]*x) % M, (v[0]*y-v[1]*x) % M)
    steps = [image(x, y) for x, y in ((0,1),(1,0),(1,-1),(0,-1),(-1,0),(-1,1))]
    pts = frontier = {(0,0)}
    radius = 0
    while len(pts) < M:
        frontier = {((p+x) % M, (q+y) % M) for p,q in frontier for x,y in steps} - pts
        if not frontier:
            raise ArithmeticError('quotient disconnected')
        pts = pts | frontier
        radius += 1
    if len(pts) != M or radius <= 2:
        raise ArithmeticError((a,b,c,radius,len(pts)))
    return radius


def ambient_hnf(q, vectors):
    # Obtain the ambient representatives solely for reporting.
    # A horizontal generator and an ambient Hermite second generator have
    # norm at most 3q, so both are in the primitive list up to sign.
    a, = [L for L,axis,x,y in vectors if not y]
    b = 3*q//a
    c, = {x % a if y>0 else (-x) % a for L,axis,x,y in vectors if abs(y)==b}
    if a*b != 3*q or a%3 or (c-b)%3:
        raise ArithmeticError('bad ambient representation')
    return a,b,c


def run():
    rows = []
    header = ('q','a','b','c','r','n','d','ell','diameter','component_lb',
              'B_star','first_three_lengths','post_component','post_strict')
    counts, residual, strict = Counter(), Counter(), Counter()
    for q in range(7,128):
        M = 3*q
        for a in range(1,q+1):
            if q % a:
                continue
            c = q//a
            for b in range(a):
                counts['lattices'] += 1
                vec = sorted(vectors(a,b,c))
                lines = [(L,axis) for L,axis,x,y in vec]
                s,t = lines[0][0],lines[1][0]
                if s < 5:
                    continue
                counts['s>=5'] += 1
                if 3*(s+t) <= 2*q:
                    counts['analytic'] += 1
                    continue
                counts['remaining lattices'] += 1
                delta = None
                for r in range(1,q+2):
                    counts['r tried'] += 1
                    n = q+1-r
                    if r > s+t:
                        continue
                    # For longer lines L-2 >= r. The two shortest give r <= s+t.
                    short = [(L,ax) for L,ax in lines if L < r+2]
                    def exception(L,ax):
                        return n == 0 or (ax and 2*n*L <= M)
                    if sum(max(0, r-L+(0 if exception(L,ax) else 2))
                           for L,ax in short) > r:
                        continue
                    if n < 2 or any(exception(*v) for v in short) or M < r+1:
                        raise ArithmeticError(('uncovered exception',q,a,b,c,r))
                    counts['r passed'] += 1
                    for d in range(n-1):
                        ell = n-d
                        if ell+3*d > q:
                            continue
                        counts['area passed'] += 1
                        m = q-ell
                        if q*r > m*(s+t):
                            continue
                        counts['two directions passed'] += 1
                        # len S = q is impossible by the last inequality since r > 0.
                        # Test increasing deductions from the same translated-path bound.
                        # Duplicated (length,axis) pairs represent distinct period lines.
                        def feasible(B, tighten):
                            deficit = 0
                            for L,ax in lines:
                                if L >= r+2 and (3*m-B)*L >= M*r+1:
                                    break  # every longer line then has upper cap >= r
                                deduction = max(B*L, int(tighten and not ax))
                                cap = min(r,L-2,(3*m*L-deduction)//M)
                                if cap < 0:
                                    return False
                                deficit += r-cap
                                if deficit > r:
                                    return False
                            return True
                        if not feasible(0,False):
                            continue
                        counts['unrefined mean passed'] += 1
                        if delta is None:
                            delta = diameter(a,b,c)
                        components = 1 + (d+delta-3)//(delta-2)
                        B = max(0, components-ell//3)
                        after = components <= ell and feasible(B, False)
                        final = after and feasible(B, True)
                        if after:
                            residual[q,r,d,ell,tuple(lines[:3])] += 1
                        if final:
                            strict[q,r,d,ell,s,t] += 1
                        abc = ambient_hnf(q, vec)
                        lens = ' '.join(str(L) for L,axis in lines[:3])
                        rows.append((q,*abc,r,n,d,ell,delta,components,B,lens,int(after),int(final)))
    if len(sys.argv) == 2:
        with open(sys.argv[1], 'w', newline='') as out:
            writer = csv.writer(out, lineterminator='\n')
            writer.writerow(header)
            writer.writerows(sorted(rows))
    elif len(sys.argv) > 2:
        raise SystemExit("Usage: python3 periods.py [trace.csv]")
    for name,number in counts.items():
        print(f'{name} = {number}')
    print('component bound passed =', sum(residual.values()))
    print('without the strict correction (q,r,d,ell,first 3 (length, axial)):', sorted(residual.items()))
    print('survivors =', sum(strict.values()))
    expected = sum(sum(d for d in range(1,q+1) if q % d == 0) for q in range(7,128))
    if counts['lattices'] != expected or strict:
        raise ArithmeticError('incomplete enumeration or unexcluded cases')


if __name__ == '__main__':
    run()
