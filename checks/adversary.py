#!/usr/bin/env python3
"""Exact negative controls for Sections 7--12. Nothing here assumes a spectral gap."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb


def demand(test,why):
    if not test:
        raise ArithmeticError(why)


def adversary(R):
    # A word that looks like a filled crystal on every 8R-ball.
    # R is a small test radius. The same construction for any R is in the manuscript.
    h = 8*R+12
    side = (4*h//3+1)*3
    sites = list(product(range(side),repeat=2))
    q = len(sites)//3
    def plus(u,i,j):
        return ((u[0]+i)%side,(u[1]+j)%side)
    def color(u):
        return (u[0]-u[1])%3
    def norm(i,j):
        return max(abs(i),abs(j),abs(i+j))
    def dist(u,v):
        i,j = (u[0]-v[0])%side,(u[1]-v[1])%side
        return min(norm(i,j),norm(i-side,j),norm(i,j-side),norm(i-side,j-side))
    def A(k):
        return (-k%side,-k%side)
    def B(k):
        return plus(A(k),1,0)
    edges = {(x,plus(x,1,0)) for x in sites if color(x)==0}
    edges -= {(A(k),B(k)) for k in range(1,h)}
    edges |= {(A(k),B(k+1)) for k in range(h)}
    degree = Counter(x for e in edges for x in e)
    demand(len(edges)==q+1,'wrong charge')
    demand({x for x in sites if color(x)!=2 and degree[x]!=1}=={A(0),B(h)},'wrong witnesses')
    demand(degree[A(0)]==degree[B(h)]==2 and dist(A(0),B(h))==2*h-1,'distance')
    demand(min(max(dist(x,A(0)),dist(x,B(h))) for x in sites)>8*R+9,'fails locally')
    demand(all(color(a)==0 and color(b)==1 and dist(a,b)==1 for a,b in edges),'wrong type')
    # At an occupied anchor, the C test fails and b_C=0. Accumulate reference
    # mass on centers. Exactly six face incidences project from each center.
    loads = Counter()
    for a,b in edges:
        y = a if b==plus(a,1,0) else b
        demand(y==a or b==plus(a,0,-1),'unexpected edge')
        i,j = dist(y,A(0)),dist(y,B(h))
        t = max(i,j)
        u,v = max(0,2*i-t),max(0,2*j-t)
        loads[a] += Q(u,u+v)
        loads[b] += Q(v,u+v)
    # Deficit for U_y and V_y together, before applying a radial weight.
    deficit = {y:2-loads[y]-2*loads[plus(y,1,0)]-2*loads[plus(y,0,1)]
               -loads[plus(y,1,1)] for y in sites}
    demand(sum(deficit.values())==-6,'mass')
    # Small exact example with a flat test window. The summed deficit argument
    # in the manuscript works unchanged with the manuscript's exponential taper.
    ball = [(i,j) for i,j in product(range(-R,R+1),repeat=2) if norm(i,j)<=R]
    nz = [(x,d) for x,d in deficit.items() if d]
    window = Counter()
    for x,d in nz:
        for i,j in ball:
            window[plus(x,i,j)] += d
    demand(sum(window.values())==-6*len(ball),'window mass')
    y = min(window,key=window.get)
    demand(window[y]<0,'no negative window')
    print(f'R={R}, side={side}, k={q+1}, q={q}, F_8R count=0, sum flat-window D={sum(window.values())}, min at {y} = {float(window[y]):.6g}')


def inverse_filter():
    # Test the stronger filter with exact inverses. For fixed l the inverse
    # expectation increases with m, so m=l is the most demanding case.
    worst = Q(0)
    for m in range(1,129):
        delta = 2*Q(2,3)**m
        x = sum(Q(comb(m,j)*2**(m-j),3**m)/(delta+Q(12*j,m)) for j in range(m+1))
        worst = max(worst,x)
        demand(x<1,'rank-one operator test')
    print('inverse filter: all 1 <= m <= l <= 128, max inverse expectation below',
          (worst.numerator*10**7//worst.denominator+1)/10**7)
    # For a crystal at side 9 the event of only AB spins has probability 2^-27.
    # Setting B=A illegally in the filter would imply 1 <= 2*(2/3)^27.
    demand(9**2//3==27 and 2*Q(2,3)**27<1,'negative control')
    print('illegal choice B=A: filter fails for the exact crystal at q=27')


if __name__ == '__main__':
    inverse_filter()
    for radius in (2,3,4):
        adversary(radius)
