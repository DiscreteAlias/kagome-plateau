"""Exact dimension upper bounds on all s>=5 tori with N=63,72,81.
Uses the chord INDEX LISTS in the supplied checks/finite/direct.py.
New rank stage, independently generated equations, no dependencies.
"""
from walks import lattices,Torus
from itertools import combinations,product

# (g,h,u,v) labels a center by (x mod g,y mod g,u floor(x/g)+v floor(y/g) mod h).
# The mod-2 calculation applies AFTER division by 2 over the integers.

CHOICES = [
    ((1,21,1,17), (10,13,15,18,21,23,25,26,28,29,30,32,33,34,40,42,43,45,48,55,58,59)),
    ((1,24,1,20), (10,11,15,18,21,23,27,30,32,33,34,36,39,41,42,43,45,51,53,54,57,65,67,68,71)),
    ((1,27,1,5), (5,8,10,11,12,20,21,23,24,31,33,34,37,38,39,41,42,44,45,47,54,61,62,65,74,76,77,80)),
    ((3,3,1,2), (3,5,6,7,13,15,17,22,24,26,30,31,38,39,42,45,47,48,51,57,58,63,65,66,69,73,75,78))
]

def bits(mask):
    while mask:
        bit=mask&-mask
        yield bit
        mask^=bit

def shape(code):
    g,h,u,v=code
    def key(x,y):
        return (x%g,y%g,(u*(x//g)+v*(y//g))%h)
    M=g*g*h
    loc={key(x,y):(x,y) for x,y in product(range(M),repeat=2)}
    if len(loc)!=M:raise ArithmeticError('quotient size')
    points=[loc[p] for p in sorted(loc)]
    def match(a,b,c):
        for x,y,z,t in [(a,0,c,b),(0,a,b,c)]:
            for _ in range(6):
                if key(x,y)==key(z,t)==key(0,0):return True
                x,y,z,t=-y,x+y,-t,z+t
        return False
    members=[L for L in lattices(M//3) if match(*L)]
    # dual honeycomb nodes: up faces in 0..M-1, down in M..2M-1
    down={key(x,y):i+M for i,(x,y) in enumerate(points)}
    ends=[(i,down[key(x+s,y+t)]) for i,(x,y) in enumerate(points)
          for s,t in [(0,0),(-1,0),(0,-1)]]
    return M,members,ends

def generate(M,ends,chords):
    # Spanning tree on faces. Each independent chord closes one fundamental
    # cycle. The coefficient of the chord on a tree edge is 0 or +/-1.
    tree=[[] for _ in range(2*M)]
    if len(set(chords))!=M+1:raise ArithmeticError('chord count')
    for j,(a,b) in enumerate(ends):
        if j not in chords:
            tree[a].append((b,j)); tree[b].append((a,j))
    parent={0:None}; queue=[0]
    for a in queue:
        for b,e in tree[a]:
            if b not in parent:parent[b]=(a,e);queue.append(b)
    if len(parent)!=2*M:raise ArithmeticError('disconnected')
    rows=[0]*len(ends)
    # XOR paths to the root. The common tail cancels.
    for j,e in enumerate(chords):
        rows[e]=1<<j
        for a in ends[e]:
            while a:
                a,k=parent[a]; rows[k]^=1<<j
    check=[0]*(2*M)
    for (a,b),mask in zip(ends,rows):
        check[a]^=mask;check[b]^=mask
    if any(check):raise ArithmeticError('cycle')
    return sorted(set(z for z in rows if z.bit_count()>1),key=lambda m:(m.bit_count(),m))

def multiples(masks,wordlist):
    # One equation for each tree-edge square and each squarefree multiplier.
    # The coefficient of any surviving word is one modulo two.
    for mask in masks:
        eq={}
        for i,w in enumerate(wordlist):
            v=mask&w
            if v and (v&(v-1)):
                for x,y in combinations(bits(v),2):
                    residual=w^x^y
                    eq[residual]=eq.get(residual,0)^(1<<i)
        yield from eq.values()

def prune(words,rows):
    # During pruning we need only columns that are alone in a row.
    while words:
        start=len(words)
        for mask in rows:
            single={}
            for w in words:
                z=w&mask
                if z and z&(z-1):
                    for x,y in combinations(bits(z),2):
                        v=w^x^y
                        single[v]=0 if v in single else w
            words.difference_update(single.values())
        if len(words)==start:return

def elimination(words,rows):
    pivots={}
    for row in multiples(rows,sorted(words)):
        while row:
            k=row.bit_length()
            if k not in pivots:
                pivots[k]=row
                break
            row^=pivots[k]
    return len(pivots)

def next_words(old,num):
    # An already zero product stays zero after any multiplication.
    out=set()
    for w in old:
        for k in range(w.bit_length(),num):
            v=w|(1<<k)
            if all((v^x) in old for x in bits(w)):out.add(v)
    return out

def main():
    pending={(q,*L) for q in (7,8,9) for L in lattices(q) if Torus(q,*L).s>=5}
    print('N  HNF count  q candidates  after pruning  rank  nullity  q+1 upper')
    for code,chords in CHOICES:
        M,labels,ends=shape(code);q=M//3
        if not labels:raise ArithmeticError(code)
        for label in labels:pending.remove((q,*label))
        rows=generate(M,ends,chords)
        words={0}
        for k in range(1,q):
            words=next_words(words,M+1)
            if 2<=k<=5:prune(words,[a for a in rows if a.bit_count()<=6])
        words=next_words(words,M+1)
        before=len(words)
        prune(words,rows)
        rank=elimination(words,rows)
        more=next_words(words,M+1)
        prune(more,rows)
        print(3*M,len(labels),before,len(words),rank,len(words)-rank,len(more),flush=True)
        if len(words)-rank!=3 or more:raise ArithmeticError(code)
    if pending:raise ArithmeticError(('missing shapes',pending))
    print('All 12 lattices covered. Use exclusive words for the matching lower bound.')
if __name__=='__main__':main()
