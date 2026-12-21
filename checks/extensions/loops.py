"""Enumerate vertex-disjoint simple honeycomb loops and rank their products."""
from collections import defaultdict
from exact import elim, SHORT
from chords import shape, CHOICES, generate
from itertools import product
from math import prod

def cycles(M,ends,chords,lim):
    adj=[[] for i in range(2*M)]
    for i,(a,b) in enumerate(ends):
        adj[a].append((b,i));adj[b].append((a,i))
    ch={e:1<<j for j,e in enumerate(chords)}
    out=defaultdict(list)
    def extend(r,u,mask,path):
        for v,e in adj[u]:
            if v==r and len(path)>1 and path[0]<e:
                loop=path+[e]
                if len(loop)<6 or len(loop)%2:raise ArithmeticError('girth')
                coeff=tuple(ch[g]*(-1)**i for i,g in enumerate(loop) if g in ch)
                if not coeff:raise ArithmeticError('no chord')
                out[len(loop)].append((mask,coeff))
            elif v>r and not (mask>>v)&1 and len(path)<lim-1:
                extend(r,v,mask|(1<<v),path+[e])
    for r in range(M):extend(r,r,1<<r,[])
    return out

def packs(out,size,need,counter):
    def rec(used,n,remain,prev,start,chosen):
        if not n:
            counter[0]+=1
            row=[]
            for p in product(*chosen):
                w=sum(map(abs,p))
                if w.bit_count()!=len(p):raise ArithmeticError('overlap')
                row.append(w if prod(p)>0 else -w)
            yield sorted(row,key=abs)
            return
        for length in range(6,min(prev,remain-6*(n-1))+1,2):
            group=out[length]
            for j in range(start if length==prev else 0,len(group)):
                m,z=group[j]
                if not m&used:
                    yield from rec(m|used,n-1,remain-length,length,j+1,chosen+[z])
    yield from rec(0,need,size,size,0,[])

def run(code,chords,extra):
    M,l,ends=shape(code)
    generate(M,ends,chords)
    q=M//3
    out=cycles(M,ends,chords,6*(1+extra))
    print('N',3*M,'code',code,'cycles',sorted((i,len(z)) for i,z in out.items()),flush=True)
    for k in range(q,q-extra-1,-1):
        counter=[0]
        p=elim(packs(out,2*M,k,counter))
        print('k',k,'configurations',counter[0],'rank',p,flush=True)

if __name__=='__main__':
    for j in [0,1,5]:run(*SHORT[j],0)
    run(*SHORT[7],2)
    run(*CHOICES[0],2)
    run(*CHOICES[1],2)
