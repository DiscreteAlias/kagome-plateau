"""Exact audit of both period budgets. No input files or external packages.
The sector k=q is the new extension. See the report for the analytic reductions.
"""
from collections import Counter
from functools import lru_cache
from math import gcd
from pathlib import Path
import csv,sys

def norm(x,y):
    return max(abs(x),abs(y),abs(x+y))

def lifts(R):
    for x in range(-R,R+1):
        for y in range(max(-R,-R-x),min(R,R-x)+1):
            yield x,y,norm(x,y)

def lattices(q):
    # periods (a,0), (c,b)
    for b in range(1,q+1):
        if q%b==0:
            a=3*q//b
            for c in range(b%3,a,3):
                yield a,b,c

class Torus:
    def __init__(self,q,a,b,c):
        self.q=q
        self.M=a*b
        self.label=q,a,b,c
        def pt(x,y):
            j,t=divmod(y,b)
            return b*((x-j*c)%a)+t
        self.pt=pt
        # One generator on each line, in the period lattice itself.
        L=[]
        for j in range(a+1):
            y=j*b
            for i in range((-self.M-j*c)//a,(self.M-y-j*c)//a+1):
                x=a*i+c*j
                if (y or x>0) and gcd(i,j)==1 and norm(x,y)<=self.M:
                    L.append((norm(x,y),x,y))
        self.L=sorted(L)
        self.s=self.L[0][0]
        if self.s<5:return
        dist=[None]*self.M
        for R in range(2,self.M+2,2):
            for x,y,A in lifts(R):
                u=pt(x,y)
                if dist[u] is None or dist[u]>A:dist[u]=A
            if None not in dist:break
        self.dist=dist
        self.D=max(dist)
        self.via={}
    def walk(self,line):
        # Minimum length of a walk of displacement (x,y) through 0 and u.
        if line in self.via:return self.via[line]
        A,x,y=line
        best=[A+2*d for d in self.dist]  # go out and back first
        # It suffices to enumerate the shorter of the two legs.
        for i,j,t in lifts(A//2+self.D):
            u,v=self.pt(i,j),self.pt(-i,-j)
            z=t+norm(x-i,y-j)
            best[u]=best[v]=min(best[u],z)
        self.via[line]=best
        return best

def failed(r,caps):
    return any(p<0 for p in caps) or sum(r-p for p in caps)>r

def pair_possible(T,r,d,ell,caps):
    # A nonzero term of B in a tree-difference basis uses one direction
    # to order >= t. The two marked coordinates use two more degrees.
    t=(d+ell-2)//(ell-1)
    active=[(T.walk(line),p) for line,p in zip(T.L,caps)
            if line[0]<p+4+2*t]
    for i,u in enumerate(T.dist):
        if u<t+2:continue
        cost=sum(r-p for p in caps)
        for w,p in active:
            v=w[i]-4-2*t
            if v<0:break
            cost+=max(0,p-v)
            if cost>r:break
        else:return True
    return False

def classify(T,excess,C,log):
    q=T.q
    for r in range(0 if excess else 1,q+excess+1):
        n=q+excess-r
        C['r tried']+=1
        caps=[min(r,A-2*int(n>0 and (bool(x*y*(x+y)) or
                 (not excess and 2*n*A>T.M)))) for A,x,y in T.L]
        if failed(r,caps):continue
        C['r after length']+=1
        if n<2:raise ValueError(('small n',T.label,n,r))
        if 4*n<=q:
            C['short n']+=1
            if excess:raise ValueError('A.2 prerequisite')
        for d in range(min(n-2,(r-excess)//2)+1):
            ell=n-d
            m=q-ell
            C['after area']+=1
            D=T.D
            if not excess and d>(ell-1)*(D-2):continue
            limits=caps
            penalty=0
            if 4*n>q:
                if excess:
                    penalty=2*int(d>0)
                elif T.L[1][0]*m<q*r:
                    # At least two strictly deficient directions imply
                    # positive degree on every line, so no free winding.
                    penalty=1+((d+D-3)//(D-2) if d else 0)
                limits=[min(p,A-2,(3*m-penalty)*A//T.M)
                        for p,(A,x,y) in zip(caps,T.L)]
                if failed(r,limits):continue
            C['after caps']+=1
            if excess:
                stop='diameter' if d>(ell-1)*(D-2) else 'SURVIVES'
            elif d and r==2*d and ell!=d:
                stop='hexagons'
            elif not pair_possible(T,r,d,ell,limits):stop='pair'
            else:stop='SURVIVES'
            log.append((*T.label,r,d,ell,m,sum(r-p for p in limits),D,penalty,stop))
            C[stop]+=1

def main(directory=None):
    for excess,first,last in [(1,7,24),(0,10,45)]:
        C=Counter();log=[]
        for q in range(first,last+1):
            for lab in lattices(q):
                C['lattices']+=1
                T=Torus(q,*lab)
                if T.s<5:continue
                C['eligible']+=1
                classify(T,excess,C,log)
        print('k=q+%d, %d<=q<=%d'%(excess,first,last))
        for k,v in C.items():print(' ',k,v)
        if directory is not None:
            with (Path(directory)/('excess.csv' if excess else 'neutral.csv')).open('w',newline='') as out:
                writer=csv.writer(out,lineterminator='\n')
                writer.writerow('q a b c r d ell m loss diameter penalty stop'.split())
                writer.writerows(log)
        if C['SURVIVES']:raise ArithmeticError([z for z in log if z[-1]=='SURVIVES'][:20])
        if excess and [C[k] for k in ('lattices','eligible','r tried','r after length','after area','diameter')]!=[458,296,6053,3296,9439,4]:
            raise ArithmeticError('unexpected excess census')
        print('  no remaining cases')

if __name__=='__main__':main(*sys.argv[1:])
