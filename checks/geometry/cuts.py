"""Cut audit. Exact sparse rational ranks, no external dependencies."""
from functools import lru_cache
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from math import gcd, comb


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


def rank(vectors):
    # Fraction-free elimination. Divide each new vector by the gcd of its entries.
    pivots = {}
    for vector in vectors:
        w = {i:x for i,x in vector.items() if x}
        while w:
            p = min(w)
            if p not in pivots:
                g = gcd(*w.values())
                pivots[p] = {i:x//g for i,x in w.items()}
                break
            a,b = w[p],pivots[p][p]
            if b != 1:
                w = {i:b*x for i,x in w.items()}
            for i,x in pivots[p].items():
                v = w.get(i,0)-a*x
                if v:
                    w[i]=v
                else:
                    w.pop(i,None)
    return len(pivots)


def closure(dist):
    n=len(dist)
    a=[list(row) for row in dist]
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if a[i][j]>a[i][k]+a[k][j]:
                    a[i][j]=a[i][k]+a[k][j]
    return tuple(map(tuple,a))


def canonical(n, edges):
    # Only permute vertices tied by degree and sorted neighbor degrees.
    neighbors=[[] for _ in range(n)]
    for i,j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    cells=defaultdict(list)
    for i,v in enumerate(neighbors):
        cells[(len(v),tuple(sorted(len(neighbors[j]) for j in v)))].append(i)
    orders=[permutations(cells[k]) for k in sorted(cells)]
    return min(tuple(sorted((min(p[i],p[j]),max(p[i],p[j])) for i,j in edges))
               for order in product(*orders)
               for p in (inverse_order(sum(order,())),))


def inverse_order(order):
    q=[0]*len(order)
    for i,v in enumerate(order):
        q[v]=i
    return q


def connected(max_n):
    # Every connected graph has a vertex whose removal preserves connectivity.
    universe={()}
    for n in range(2,max_n+1):
        universe={canonical(n, g+tuple((i,n-1) for i in range(n-1) if mask>>i&1))
                  for g in universe for mask in range(1,1<<(n-1))}
        yield n,sorted(universe)


@lru_cache(None)
def predicted(d):
    """Dimension recurrence from the restriction filtration."""
    m=len(d)
    result=Counter({0:1})
    if m>=2:
        result[1]=m-1
    for size in range(2,m+1):
        for s in combinations(range(m),size):
            if any(d[i][j]==1 for i,j in combinations(s,2)):
                continue
            sub=closure([[max(0,d[i][j]-2) for j in s] for i in s])
            keep=[i for i in range(size) if all(sub[i][j] for j in range(i))]
            contracted=tuple(tuple(sub[i][j] for i in keep) for j in keep)
            for deg,mult in predicted(contracted).items():
                result[size+deg]+=mult
    return result


@lru_cache(None)
def direct(d):
    """Dimension from ordinary directional derivatives in terminal-tree coordinates."""
    m=len(d)
    paths=[None]*m
    paths[0]=(0,)*(m-1)
    limits=[]
    used={0}
    for step in range(m-1):
        length,i,j=min((d[i][j],i,j) for i in used for j in range(m) if j not in used)
        v=list(paths[i])
        v[step]=1
        paths[j]=tuple(v)
        limits.append(length)
        used.add(j)
    # z = sum x_e (b_child - b_parent). For each terminal pair the
    # corresponding direction in the x variables is a signed tree path.
    ops=[]
    for i,j in combinations(range(m),2):
        p=[(a,k-l) for a,(k,l) in enumerate(zip(paths[i],paths[j])) if k!=l]
        if len(p)>=2 and sum(limits[a] for a,_ in p)>d[i][j]:
            ops.append((d[i][j]+1,p))
    matrix=defaultdict(list)
    for exp in product(*(range(h+1) for h in limits)):
        column={}
        for index,(h,path) in enumerate(ops):
            if sum(exp[a] for a,_ in path)<h:
                continue
            # Coefficient of t^h after translation in this direction.
            for powers in product(*(range(exp[a]+1) for a,_ in path)):
                if sum(powers)!=h:
                    continue
                tail=list(exp)
                value=1
                for (a,sign),r in zip(path,powers):
                    value*=comb(exp[a],r)*sign**r
                    tail[a]-=r
                column[(index,tuple(tail))]=value
        matrix[sum(exp)].append(column)
    return Counter({n:len(v)-rank(v) for n,v in matrix.items()})


def families(n,graph):
    # Enumerate all edge-disjoint families on the full graph. Representatives
    # avoid vertex zero. Their restrictions can become repeated linear forms.
    cuts=[]
    for mask in range(2,1<<n,2):
        edges=sum(1<<k for k,(i,j) in enumerate(graph) if ((mask>>i)^(mask>>j))&1)
        cuts.append((mask,edges))
    result=[]
    def visit(start,used,masks):
        if len(masks)>=2:
            result.append(masks)
        for i in range(start,len(cuts)):
            mask,edges=cuts[i]
            if not edges & used:
                visit(i+1,used|edges,masks+(mask,))
    visit(0,0,())
    return result


@lru_cache(None)
def polynomial(masks):
    # Monomials encoded by exponents in nonoverlapping 4-bit positions.
    term={0:1}
    for mask in masks:
        choices=[1<<(4*i) for i in range(mask.bit_length()) if mask>>i&1]
        new=Counter()
        for idx,k in term.items():
            for e in choices:
                new[idx+e]+=k
        term=new
    return term


def product_ranks(fams, terminals):
    allbits=sum(1<<i for i in terminals)
    root=1<<terminals[0]
    blocks=defaultdict(set)
    for fam in fams:
        forms=tuple(sorted(allbits & (~mask if mask&root else mask) for mask in fam))
        if forms[0]:
            blocks[len(fam)].add(forms)
    dims=Counter({0:1,1:len(terminals)-1})
    for n,block in blocks.items():
        dims[n]=rank(polynomial(masks) for masks in block)
    return dims


def check_cuts(max_n):
    graphs=tests=proper=0
    for n,universe in connected(max_n):
        for graph in universe:
            graphs+=1
            a=[[0 if i==j else 1000 for i in range(n)] for j in range(n)]
            for i,j in graph:
                a[i][j]=a[j][i]=1
            dist=closure(a)
            fams=families(n,graph)
            for m in range(2,n+1):
                for D in combinations(range(n),m):
                    d=tuple(tuple(dist[i][j] for j in D) for i in D)
                    true=direct(d)
                    cuts=product_ranks(fams,D)
                    pred=predicted(d)
                    require(+true==+cuts==+pred,(graph,D,true,cuts,pred))
                    tests+=1
                    proper+=(m<n)
        print(f"  n={n}: {len(universe)} connected graph representatives",flush=True)
    print(f"Cuts: {graphs} graphs, {tests:,} terminal sets, {proper:,} proper. All three dimension counts agree.")


if __name__=="__main__":
    check_cuts(7)
