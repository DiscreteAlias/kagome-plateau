"""Independent placement search after the unrefined mean bound.
The diameter test, component formula and strict deduction are not used.
"""
import csv
from collections import Counter
from pathlib import Path
from torus import Torus, check, rho

steps=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))

class Grid:
    def __init__(self, T):
        self.T = T
        # First discoveries in this unweighted graph minimize distance.
        points = {(0,0,0):(0,0)}
        def key(v):
            return T.point(*v)
        horizon=[(0,0)]
        while len(points)<T.M:
            nxt=[]
            for x,y in horizon:
                for a,b in steps:
                    v=x+a,y+b
                    if key(v) not in points:
                        points[key(v)]=v
                        nxt.append(v)
            horizon=nxt
        self.idx={p:i for i,p in enumerate(points)}
        self.pos=list(points.values())
        self.D=[[rho(*points[T.point(x-u,y-v)]) for u,v in self.pos] for x,y in self.pos]
        self.block=[sum(1<<i for i,k in enumerate(row) if k<2) for row in self.D]
        self.M=T.M
        self.L=T.lines()

    def independent(self,n):
        # Translate a mark to zero, then add the others in increasing order.
        def rec(sofar,todo):
            if len(sofar)==n:
                yield sofar
                return
            while todo.bit_count()>=n-len(sofar):
                bit=todo&-todo
                todo-=bit
                u=bit.bit_length()-1
                yield from rec(sofar+(u,),todo & ~self.block[u])
        yield from rec((0,),((1<<self.M)-1) & ~self.block[0])

    def tree(self, S):
        # Prim's algorithm for the weights dist(u,v)-2.
        d=0
        pool={p:self.D[0][p] for p in S[1:]}
        while pool:
            v=min(pool,key=pool.get)
            d+=pool.pop(v)-2
            for p in pool:
                if self.D[v][p]<pool[p]:
                    pool[p]=self.D[v][p]
        return d

    def masks(self, L):
        a,_,x,y=L
        # Take one shortest path (two straight portions) and translate it.
        z,w=x,y
        path=[]
        while z or w:
            path.append((x-z,y-w))
            for i,j in steps:
                if rho(z-i,w-j)<rho(z,w):
                    z,w=z-i,w-j
                    break
        check(len(path)==a, 'non-geodesic')
        return {sum(1<<p for p in {self.idx[self.T.point(i+u,j+v)] for i,j in path})
                for u,v in self.pos}

    def run(self,r,d,ell):
        C=Counter()
        M=[(line[0],self.masks(line)) for line in self.L[:6]]
        # Use only the first six lines and count distinct visited marks.
        for S in self.independent(ell):
            C['all']+=1
            if self.tree(S)<d:
                C['tree']+=1
                continue
            mask=sum(1<<i for i in S)
            total=0
            for a,walks in M:
                b=max((mask&w).bit_count() for w in walks)
                total+=max(0,r-a+2*max(1,b))
                if total>r:
                    C['walk']+=1
                    break
            if total<=r:
                C['live']+=1
                raise ArithmeticError(('unexcluded placement',self.T.code,r,d,ell,S))
        return C


def run(folder):
    folder=Path(folder)
    total,late=Counter(),Counter()
    with (folder/'ledger.csv').open(newline='') as src, (folder/'placements.csv').open('w',newline='') as dst:
        w=csv.writer(dst,lineterminator='\n')
        w.writerow("q a b c r d ell placements tree walk survivors".split())
        for row in csv.DictReader(src):
            g,h,u,v,r,d,ell=[int(row[k]) for k in 'g h u v r d ell'.split()]
            G=Grid(Torus(g,h,u,v))
            C=G.run(r,d,ell)
            check(C['all']==C['tree']+C['walk'], row)
            w.writerow([*G.T.label(),r,d,ell,C['all'],C['tree'],C['walk'],C['live']])
            total.update(C)
            if row['rejected_by']=='strict':
                late.update(C)
    for name,C in [('All residual cases',total),('Last seven cases',late)]:
        print(f"  {name}: {C['all']:,} rooted placements. "
              f"Tree {C['tree']:,}, walk {C['walk']:,}, left {C['live']}.")


if __name__=='__main__':
    run("results")
