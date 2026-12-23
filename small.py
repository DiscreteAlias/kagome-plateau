"""Small, standalone check of the two original trial energies. Python 3.10+.
Only the two files in original/ are needed. The embedding proof is in the note.
"""
from fractions import Fraction
from gzip import decompress
from itertools import combinations
from pathlib import Path
from struct import unpack

steps = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
centers = [(0,0),(1,1),(-1,2),(0,3)]
sites = [(2*x+i,2*y+j) for x,y in centers for i,j in steps]
sites += [(1,1),(-1,2),(1,4),(0,3),(-1,5)]
def sq(i,j):
    a,b = sites[i]
    x,y = sites[j]
    return (a-x)**2+(a-x)*(b-y)+(b-y)**2

edges = [(i,j) for i,j in combinations(range(29),2) if sq(i,j)==1]
if len(set(sites))!=29 or len(edges)!=44:
    raise ValueError('geometry')

for hard in (False,True):
    name = 'nonadjacent' if hard else 'heisenberg'
    raw = decompress((Path(__file__).parent/'original'/(name+'.i16.gz')).read_bytes())
    a = iter(unpack('<%dh'%(len(raw)//2),raw))
    seen = {}
    D = P = hop = 0
    for c in combinations(range(29),5):
        s = frozenset(c)
        count = sum(i in s and j in s for i,j in edges)
        if hard and count:
            continue
        v = next(a)
        D += v*v
        P += v*v*count
        # Once per unordered exchange. The two matrix elements are each 1/2.
        for i,j in edges:
            if (i in s) != (j in s):
                hop += v*seen.get(s ^ {i,j},0)
        seen[s] = v
    if next(a,None) is not None or len(seen)!=(32425 if hard else 118755):
        raise ValueError('basis')
    if hard and P:
        raise ValueError('Delta dependence')
    energy = Fraction(5*D+hop+P,D)
    goal = Fraction(77,250) if hard else Fraction(21,100)
    if not 0<energy<goal:
        raise ValueError('upper bound')
    print(name, 'Delta=1', energy, '<',goal,'| pair weight',P)
