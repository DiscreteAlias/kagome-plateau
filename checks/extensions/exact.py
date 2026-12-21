"""Characteristic-zero dimensions by signed integer elimination.
Each live monomial is encoded by the bit mask of its chord variables.
Each input row is a sequence of signed masks, without repeated columns.
The sign of a mask is its coefficient. Pivots use arbitrary-precision integers.
"""
from chords import CHOICES,shape,generate,bits,next_words,prune
from walks import Torus
from itertools import combinations
from math import gcd
from collections import Counter,defaultdict
import heapq,sys

def signed(M,ends,chords):
    # Orient every edge from its first node to its second node.
    t=[[] for i in range(2*M)]
    for i,(a,b) in enumerate(ends):
        if i not in chords:t[a].append((b,i));t[b].append((a,i))
    vals=[{} for i in ends]
    for j,c in enumerate(chords):
        a,b=ends[c]
        vals[c][1<<j]=1
        Q=[a];par={a:None}
        for u in Q:
            for v,e in t[u]:
                if v not in par:
                    par[v]=u,e
                    Q.append(v)
        u=b
        while u!=a:
            v,e=par[u]
            vals[e][1<<j]=1 if ends[e]==(u,v) else -1
            u=v
    for u in range(2*M):
        r=Counter()
        for e,p in enumerate(ends):
            if u in p:r.update(vals[e])
        if any(r.values()):raise ArithmeticError('bad signed cycle')
    out={}
    for z in vals:
        if len(z)<2:continue
        first=z[min(z)]
        z={i:j*first for i,j in z.items()}
        h=sum(z)
        if h in out and out[h]!=z:raise ArithmeticError
        out[h]=z
    return out

def signed_rows(words,relations):
    for mask,coeff in relations.items():
        tmp=defaultdict(list)
        for w in words:
            z=w&mask
            if z and z&(z-1):
                for i,j in combinations(bits(z),2):
                    tmp[w-i-j].append(w*coeff[i]*coeff[j])
        yield from tmp.values()

def elim(rows,history=None):
    # elimination with minimum row length and a rare pivot in the selected row
    matrix=[]
    queue=[]
    incidence=defaultdict(set)
    keys=set()
    for a in rows:
        t=tuple(a if a[0]>0 else [-v for v in a])
        if t in keys:continue
        keys.add(t)
        j=len(matrix)
        for u in t:incidence[abs(u)].add(j)
        matrix.append({abs(u):1 if u>0 else -1 for u in t})
        queue.append((len(a),j))
    del keys
    heapq.heapify(queue)
    piv=0
    while queue:
        l,j=heapq.heappop(queue)
        row=matrix[j]
        if len(row)!=l or not l:continue
        h=min(row,key=lambda w:(len(incidence[w]),abs(row[w]),w))
        piv+=1
        for w in row:incidence[w].remove(j)
        matrix[j]={}
        others=incidence.pop(h)
        if history is not None:history.append((h,row))
        if not others:continue
        # The update b * other - a * pivot is reversible over Q with
        # the pivot row kept. Divide any common content to control sizes.
        for i in others:
            orig=matrix[i]
            prev=len(orig)
            a=orig.pop(h)
            b=row[h]
            if b!=1:
                for z in orig:orig[z]*=b
            for z,f in row.items():
                if z==h:continue
                if z in orig:
                    diff=orig[z]-a*f
                    if diff:orig[z]=diff
                    else:
                        del orig[z];incidence[z].remove(i)
                else:orig[z]=-a*f;incidence[z].add(i)
            if orig:
                if abs(b)>1 or abs(a)>1:
                    d=gcd(*orig.values())
                    if d>1:
                        for z in orig:orig[z]//=d
                if prev!=len(orig):heapq.heappush(queue,(len(orig),i))
    if any(matrix) or any(incidence.values()):raise ArithmeticError('unfinished rank')
    return piv

# Short periods and the independent second basis for the 72-spin comparison.
SHORT=[
    ((3, 1, 0, 0), (4, 7, 8, 9, 12, 13, 15, 17, 25, 26)),
    ((1, 12, 4, -1), (7, 8, 9, 10, 14, 19, 20, 21, 25, 26, 27, 30, 32)),
    ((1, 15, 5, 1), (4, 6, 7, 10, 15, 17, 18, 19, 21, 22, 24, 27, 32, 36, 37, 40)),
    ((3, 2, 0, 1), (4, 5, 10, 13, 20, 22, 23, 24, 25, 27, 30, 31, 37, 38, 39, 41, 42, 45, 52)),
    ((1, 21, 7, -1), (4, 7, 9, 11, 13, 18, 19, 21, 24, 28, 31, 32, 33, 34, 37, 46, 48, 51, 53, 57, 58, 61)),
    ((2, 3, 1, -1), (3, 4, 7, 8, 10, 13, 15, 16, 21, 22, 28, 29, 30)),
    ((1, 18, -4, -5), (6, 9, 10, 14, 19, 21, 23, 26, 28, 29, 31, 32, 33, 35, 36, 40, 44, 48, 49)),
    ((2, 6, 1, -1), (4, 5, 6, 9, 10, 16, 17, 19, 22, 27, 29, 30, 31, 35, 38, 40, 42, 44, 45, 49, 55, 56, 60, 64, 68)),
    ((2, 6, 2, 1), (3, 4, 9, 10, 14, 15, 16, 21, 26, 28, 30, 34, 40, 42, 46, 47, 51, 52, 55, 57, 59, 60, 61, 66, 69)),
]

def evaluate(code,chords):
    M,labels,ends=shape(code)
    if not labels:raise ArithmeticError('ineligible code')
    rel=signed(M,ends,chords)
    rows=generate(M,ends,chords)
    if set(rel)!=set(rows):raise ArithmeticError('inconsistent supports')
    old={0}
    dims=[1]
    print('N',3*M,'s',Torus(M//3,*labels[0]).s,'chart',code,'(a,b,c)',labels)
    for k in range(1,M//3+2):
        old=next_words(old,M+1)
        # Only zero monomials are discarded here. Never drop a variable
        # just because it was an elimination pivot in a preceding degree.
        prune(old,rows)
        p=elim(signed_rows(sorted(old),rel))
        dims.append(len(old)-p)
        print(' k',k,'variables',len(old),'rank',p,'nullity',dims[-1],flush=True)
    print(' complex dimensions',dims,flush=True)
    return dims

if __name__=='__main__':
    if len(sys.argv)>1:
        # Optional checks of only a specified subset, e.g. python3 exact.py 7 8
        for i in sys.argv[1:]:evaluate(*SHORT[int(i)])
    else:
        a,b=(evaluate(*c) for c in CHOICES[:2])
        if a!=[1,22,190,785,1436,617,21,3,0]:raise ArithmeticError(a)
        if b!=[1,25,253,1293,3303,3207,253,24,3,0]:raise ArithmeticError(b)
        ctrl=[evaluate(*c) for c in SHORT]
        if ctrl[-1]!=ctrl[-2]:raise ArithmeticError('two bases disagree')
        print('Signed integer ranks agree on the two s=4 charts.')
