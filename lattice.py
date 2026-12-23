"""Generate the complete Cartesian-period torus in Misaki's oriented-edge convention.
The integer pair at a site is its doubled midpoint in the triangular basis.
This module uses no code or graph files from the earlier note.
"""
from itertools import combinations, product
from collections import Counter

def require(p, msg):
    if not p:
        raise ValueError(msg)

def add(a,b):
    return a[0]+b[0], a[1]+b[1]

def twice(a):
    return 2*a[0],2*a[1]

def mod(a,n):
    return a[0]%n, a[1]%n

DIR = ((1,0),(0,-1),(-1,1))
CYCLE = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
A = ((0,0),(1,1),(-1,2),(0,3))
def ring(c):
    return tuple(add(twice(c),d) for d in CYCLE)

def triangles(L):
    for x in product(range(L),repeat=2):
        def e(a,i):
            return mod(add(twice(add(x,a)),DIR[i]),2*L)
        yield (e((0,0),0),e((1,0),2),e((0,1),1))
        yield (e((0,0),0),e((1,0),1),e((1,-1),2))

def graph(L):
    faces = list(triangles(L))
    count = Counter(tuple(sorted(pair)) for f in faces for pair in combinations(f,2))
    require(len(count)==6*L*L and set(count.values())=={1}, 'bond multiplicity')
    nb = {}
    for p,q in count:
        nb.setdefault(p,set()).add(q)
        nb.setdefault(q,set()).add(p)
    require(len(nb)==3*L*L, 'volume')
    for p,v in nb.items():
        require(len(v)==4 and v=={mod(add(p,d),2*L) for d in CYCLE if mod(add(p,d),2*L) in nb},
                'edge list vs nearest-neighbor distance')
    return faces, set(count), nb

def cluster():
    # Use the smallest admissible torus. No period wraps in centered coordinates.
    L=9
    faces,edges,nb=graph(L)
    r = tuple(p for a in A for p in ring(a))
    rr = {mod(p,2*L):i for i,p in enumerate(r)}
    # Find all bridges dynamically. Order only for decoding the original byte streams.
    bridge = {tuple(sorted(rr[q] for q in v)): p for p,v in nb.items() if v <= rr.keys()}
    keys = [(0,1,9,10),(1,2,16,17),(7,8,22,23),(8,9,12,17),(12,13,21,22)]
    require(set(bridge)==set(keys), 'unexpected bridges')
    sites = r + tuple(tuple((x+L)%(2*L)-L for x in bridge[k]) for k in keys)
    pos = {mod(p,2*L):i for i,p in enumerate(sites)}
    require(len(pos)==29, 'sites')
    pairs = sorted(tuple(sorted((pos[p],pos[q]))) for p,q in edges if p in pos and q in pos)
    ext = [len(nb[p]-pos.keys()) for p in pos]
    parts = [tuple(pos[p] for p in f if p in pos) for f in faces if set(f)&pos.keys()]
    require((len(pairs),sum(ext),Counter(map(len,parts)))==(44,28,{2:14,3:10}), 'boundary')
    return sites, pairs, ext, parts
