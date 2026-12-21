"""Independent second implementation for the proposed neutral extension.
Generate shortest-basis charts, identify all HNF labels in their point group
orbits, and compute the two-leg lengths by graph searches in the cover.
Only reads the first implementation's CSV after computing its own census.
"""
from collections import Counter
from math import isqrt, gcd
from pathlib import Path
import csv, sys

def area(p,z):
    return p[0]*z[1]-p[1]*z[0]

def length(p):
    x,y=p
    return (abs(x)+abs(y)+abs(x+y))//2

def lattices(M):
    for s in range(5,isqrt(4*(M//3))+1):
        for b in range(s//2+1):
            a=s-b
            if (a-b)%3: continue
            for h in range(s):
                u,r=divmod(a*h-M,s)
                if r or (2*u-h)%3: continue
                yield (a,b),(u,h-u)

def labels(w,v):
    # Reduce each transformed basis using Bezout on the y coordinates.
    sol=set()
    for _ in range(2):
        for _ in range(6):
            X,Y=w
            U,V=v
            i,j=Y,V
            x,y=X,U
            while j:
                k=i//j
                i,j=j,i-k*j
                x,y=y,x-k*y
            b=abs(i)
            a=abs(area(w,v))//b
            sol.add((a,b,(x if i>0 else -x)%a))
            w,v=(-Y,X+Y),(-V,U+V)
        w,v=w[::-1],v[::-1]
    return sol

def directions(w,v):
    # If z = iw + jv has length <= M, the determinant bounds imply
    # |i|<=length(v), |j|<=length(w). Choose the half-plane j>=0.
    M=area(w,v)
    lines=[]
    for j in range(length(w)+1):
        for i in range(-length(v),length(v)+1):
            if (j==0 and i<0) or gcd(i,j)!=1: continue
            z=(i*w[0]+j*v[0],i*w[1]+j*v[1])
            if length(z)<=M: lines.append((length(z),z))
    return sorted(lines)

steps=[(1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1)]
def bfs(key,radius):
    queue=[(0,0)]
    dist={key(0,0):0}
    for x,y in queue:
        d=dist[key(x,y)]
        if d>=radius: continue
        for h,k in steps:
            p=x+h,y+k
            which=key(*p)
            if which not in dist:
                queue.append(p)
                dist[which]=d+1
    return dist

def evaluate(w,v,ls):
    M=area(w,v)
    q=M//3
    def key(x,y):
        return (area(w,(x,y))%M,area((x,y),v)%M)
    dists=bfs(key,M)
    if len(dists)!=M: raise ArithmeticError('quotient')
    D=max(dists.values())
    cache={}
    def walk(z,A):
        if z not in cache:
            # Enumerate the entire first leg, without reversing the walk.
            ball=bfs(lambda x,y:(x,y),A+2*D)
            via={}
            for (x,y),l1 in ball.items():
                l2=ball.get((z[0]-x,z[1]-y))
                if l2 is None: continue
                e=key(x,y)
                via[e]=min(via.get(e,10*M),l1+l2)
            if set(via)!=set(dists):raise ArithmeticError('missing two-leg path')
            cache[z]=via
        return cache[z]
    for n in range(q):
        r=q-n
        initial=[]
        for A,(x,y) in ls:
            axial=0 in (x,y,x+y)
            save=2 if n and (not axial or 2*n>M//A) else 0
            initial.append(max(0,r-A+save))
        if sum(initial)>r:continue
        if n<2:raise ArithmeticError('small n')
        for d in range(r//2+1):
            ell=n-d
            m=r+d
            if ell<2 or d>(ell-1)*(D-2):continue
            loss=initial.copy()
            b=0
            if n>q//4:
                if ls[1][0]*m<q*r:
                    b=1
                    while (b-1)*(D-2)<d:b+=1
                for i,(A,z) in enumerate(ls):
                    # Count missing degrees starting at the previous loss.
                    # Negative caps disqualify a row even on one line alone.
                    while (r-loss[i])*M>A*(3*m-b):loss[i]+=1
                    if loss[i]>r: break
            if sum(loss)>r:continue
            if d>0 and 2*d==r and d!=ell:
                reason='hexagons'
            else:
                t=0
                while t*(ell-1)<d:t+=1
                candidates={e:sum(loss) for e,h in dists.items() if h>=2+t}
                for i,(A,z) in enumerate(ls):
                    if A>=r+4+2*t or not candidates:break
                    tab=walk(z,A)
                    for e in tuple(candidates):
                        candidates[e]+=max(0,r+4+2*t-tab[e]-loss[i])
                        if candidates[e]>r:del candidates[e]
                if candidates:raise ArithmeticError(('survivor',w,v,r,d,candidates))
                reason='pair'
            yield (r,d,ell,m,sum(loss),D,b,reason)

def tile():
    # Cardinalities and shape of the equality case in the planar lift.
    disk=bfs(lambda x,y:(x,y),2)
    def strips(p):
        return p[0],p[1],sum(p)
    def widths(S):return tuple(len(set(row)) for row in zip(*map(strips,S)))
    ring={z for z in disk if disk[z]<=1}
    if widths(ring)!=(3,3,3):raise ArithmeticError
    for v in set(disk)-ring:
        if sum(widths(ring|{v}))<=9:raise ArithmeticError('extra cell')
    faces=Counter()
    for x,y in disk:
        for i in range(6):
            d,e=steps[i-1],steps[i]
            f={(x,y),(x+d[0],y+d[1]),(x+e[0],y+e[1])}
            if (f<=disk.keys()) != bool(f&ring):raise ArithmeticError('coverage')
            if f<=disk.keys():faces[len(f&ring)]+=1
    if faces!=Counter({1:36,2:18,3:18}): raise ArithmeticError(faces)
    print('Seven-cell tile gives 6 internal and 18 boundary triangles.')
    print('All 12 possible adjacent additions increase the total projected width.')

def main(file):
    result=set()
    seen=set()
    for q in range(10,46):
        for w,v in lattices(3*q):
            ls=directions(w,v)
            if ls[0][0]!=length(w):continue
            labs={(q,*abc) for abc in labels(w,v)}
            if labs<=seen:continue
            if seen&labs:raise ArithmeticError('partial orbit')
            seen.update(labs)
            for line in evaluate(w,v,ls):
                for l in labs:result.add((*l,*line))
    print('Eligible HNF labels via shortest charts',len(seen))
    print('Ledger rows via determinant coordinates and BFS',len(result))
    print('Tiling and pair counts',*[sum(z[-1]==k for z in result)for k in ('hexagons','pair')])
    with file.open() as f:
        data=csv.reader(f);next(data)
        target={(*map(int,z[:-1]),z[-1])for z in data}
    if len(seen)!=1293 or target!=result:
        raise ArithmeticError(('chart disagreement',len(seen),sorted(result^target)[:5]))
    print('Every column agrees with the first calculation.')
    tile()

if __name__=='__main__':
    main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'records'/'neutral.csv')

