"""Check integer vectors directly against individual spin bonds, using Python integers.
Run audit.py as the entry point. This module never calls a variational optimizer.
"""
import gzip
import struct
from pathlib import Path
from itertools import combinations
from fractions import Fraction as Fr
from collections import defaultdict
from lattice import cluster, require
ROOT=Path(__file__).resolve().parent

def read_vector(path,hard,fresh,sites,pairs):
    # Reindex both formats into the same bit masks in the original ring order.
    edge_bits = [(1<<i)|(1<<j) for i,j in pairs]
    masks = (sum(1<<i for i in c) for c in combinations(range(29),5))
    words = [s for s in masks if not hard or all(s&b!=b for b in edge_bits)]
    require(len(words)==(32425 if hard else 118755),'basis size')
    if fresh:
        perm = [i for i in sorted(range(29),key=sites.__getitem__)]
        def code(s):
            return sum(1<<j for j,i in enumerate(perm) if s&(1<<i))
        words.sort(key=code)
    fmt = 'i' if fresh else 'h'
    raw = gzip.decompress(path.read_bytes())
    a = struct.unpack('<%d%s'%(len(words),fmt),raw)
    return {s:w for s,w in zip(words,a) if w}

def gram(vector,parts):
    # Direct norm of the triangle lowering-in-particle-number map.
    f=leak=0
    for part in parts:
        row=defaultdict(int)
        for i in part:
            mask=1<<i
            for s,v in vector.items():
                if s&mask:
                    row[s-mask]+=v
        z=sum(x*x for x in row.values())
        f+=z
        if len(part)==2:
            leak+=z
    return f,leak

def measure(y,n,bonds,ext,k):
    # A diagonal shift of -Delta/2 per unlike bond, transverse swap +1/2,
    # and +h per down spin, all relative to the polarized state.
    D=sum(v*v for v in y.values())
    require(D>0 and all(s.bit_count()==k and 0<=s<1<<n for s in y),'state')
    pop=[sum(v*v for s,v in y.items() if s&(1<<i)) for i in range(n)]
    require(sum(pop)==k*D, 'magnetization')
    tables={}
    P=Uinner=hop2=unsigned2=0
    for i,j in bonds:
        a,b=1<<i,1<<j
        both=u=h2=pos=0
        for s,v in y.items():
            bits=s&(a|b)
            if bits==a|b:
                both+=v*v
            elif bits:
                u+=v*v
                term=v*y.get(s^(a|b),0)
                h2+=term
                pos+=abs(term)
        require(h2%2==0 and pop[i]+pop[j]-2*both==u,'bond statistics')
        tables[(i,j)]=(u,h2)
        P+=both
        Uinner+=u
        hop2+=h2
        unsigned2+=pos
    Uout=sum(d*p for d,p in zip(ext,pop))
    U=Uinner+Uout
    require(U==4*k*D-2*P,'domain wall identity')
    # Collect coefficients in the raw Hamiltonian at h = 1 + 2 Delta.
    A=Fr(2*k*D+hop2,2)
    C=Fr(4*k*D-U,2)
    require(A.denominator==1 and C==P,'longitudinal coefficient')
    return dict(norm=D,pop=pop,tables=tables,inner=Uinner,outer=Uout,swap2=hop2,
                unsigned2=unsigned2,pair=P,base=int(A),k=k)

def ring_data():
    # One alternating flip on a hexagon, with two outgoing bonds per spin.
    b=sorted(tuple(sorted((i,(i+1)%6))) for i in range(6))
    y={1<<i:(-1)**i for i in range(6)}
    r=measure(y,6,b,[2]*6,1)
    require(r['base']==r['pair']==0,'background')
    z=y.copy()
    z[1]*=-1
    require(measure(z,6,b,[2]*6,1)['base']==4,'sign-flip test')
    return r

def check_one(hard, freshdir=None, reference=True):
    fresh=freshdir is not None
    sites,bonds,ext,parts=cluster()
    if fresh:
        file=freshdir/('fresh-hard.i32.gz' if hard else 'fresh-full.i32.gz')
    else:
        file=ROOT/'original'/('nonadjacent.i16.gz' if hard else 'heisenberg.i16.gz')
    y=read_vector(file,hard,fresh,sites,bonds)
    r=measure(y,29,bonds,ext,5)
    D,P,A=r['norm'],r['pair'],r['base']
    F,leak=gram(y,parts)
    require(F==2*A and (P==0)==hard,'incidence check and exclusion')
    require(leak>0, 'expected nonzero sum on boundary triangles')
    e=Fr(A+P,D)
    bound=Fr(77,250) if hard else Fr(21,100)
    if not fresh:
        target=(19423135533,11934278734,0) if hard else (24209798462,8086166452,1037375469)
        require((D,F,P)==target,'original table mismatch')
    else:
        bound=Fr(307216,10**6) if hard else Fr(209833,10**6)
        if reference:
            target=FRESH_HARD if hard else FRESH_FULL
            require((D,F,P)==target,'fresh table mismatch')
    margin=bound.numerator*D-bound.denominator*(A+P)
    require(margin>0 and 0<e<bound,'strict upper bound')
    # Mutations have definite, wrong consequences at Delta = 1.
    isolated=e+Fr(r['outer'],2*D)
    stripped=5+Fr(r['unsigned2']+2*P,2*D)
    doubles=5+Fr(r['swap2']+P,D)
    require(isolated>bound and stripped>bound and doubles<0,'negative controls')
    print(file.name, 'nonzero',len(y))
    print('  D',D,'internal unlike',r['inner'],'outgoing unlike',r['outer'])
    print('  twice swap',r['swap2'],'F',F,'P',P,'boundary row sum of squares',leak)
    print('  affine numerator',A,'+',P,'* Delta; denominator',D)
    print('  Delta=1',e,'<',bound,'cross-product slack',margin)
    print('  decimal %.12f | drop exterior %.6f | abs %.6f | double hops %.6f' %
          tuple(map(float,(e,isolated,stripped,doubles))))
    return r

FRESH_FULL=(1446782072715343,483169036009446,61997416477268)
FRESH_HARD=(1157702278275485,711327249958786,0)
