"""Distinguish finite tori using the hard-hexagon counts in Schnack et al.
These are independent-set counts, not kernel dimensions.
"""
from walks import lattices,Torus
from collections import Counter
from functools import lru_cache
def counts(T):
    q,a,b,c=T.label
    def point(i,j):
        return T.pt(i//b-j//b,i%b-j%b)
    unit={T.pt(x,y) for x,y in [(0,0),(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]}
    adj=[sum(1<<j for j in range(T.M) if point(i,j) in unit)for i in range(T.M)]
    @lru_cache(None)
    def rec(mask):
        if not mask:return (1,)+(0,)*q
        t=mask&-mask
        A=rec(mask^t)
        B=rec(mask&~adj[t.bit_length()-1])
        return tuple(z+y for z,y in zip(A,(0,)+B))
    return rec((1<<T.M)-1)
if __name__=='__main__':
    for q,ref in [(7,(1,21,147,406,399,105,21,3)),(8,(1,24,204,752,1218,816,212,24,3))]:
        results=Counter()
        for lab in lattices(q):
            T=Torus(q,*lab);v=counts(T)
            results[T.s,v]+=1
            if v==ref:print('matched table',9*q,'(a,b,c)',lab,'s',T.s)
        for (s,v),z in sorted(results.items()):print('N',9*q,'s',s,'labels',z,'counts',v)
        if not any(v==ref for s,v in results):raise ArithmeticError('unmatched reference')

