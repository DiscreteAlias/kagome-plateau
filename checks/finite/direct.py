"""A separate algebraic exclusion for every compatible 63-, 72- and 81-spin
torus with shortest period at least five. No cut bounds or period budgets.
"""
from collections import Counter
from torus import Torus, tori, check

# Each tuple is a quotient and the spin indices left after eliminating a tree.
# The choices affect the cost of the calculation. The script verifies every tree.
CHOICES = [
    ((1,21,1,17), (10,13,15,18,21,23,25,26,28,29,30,32,33,34,40,42,43,45,48,55,58,59)),
    ((1,24,1,20), (10,11,15,18,21,23,27,30,32,33,34,36,39,41,42,43,45,51,53,54,57,65,67,68,71)),
    ((1,27,1,5), (5,8,10,11,12,20,21,23,24,31,33,34,37,38,39,41,42,44,45,47,54,61,62,65,74,76,77,80)),
    ((3,3,1,2), (3,5,6,7,13,15,17,22,24,26,30,31,38,39,42,45,47,48,51,57,58,63,65,66,69,73,75,78))
]


def forms(T, chords):
    # Number a spin 3*i+j by the up face i, in lexicographic order of
    # quotient labels, and the down face offset j = zero, -e1 or -e2.
    M = T.M
    positions = {T.point(x,y):(x,y) for x in range(M) for y in range(M)}
    index = {p:i for i,p in enumerate(sorted(positions))}
    incident = [[] for _ in range(2*M)]
    ends = []
    stars = [[] for _ in range(M)]
    for p in sorted(positions):
        x,y = positions[p]
        a = index[p]
        b = index[T.point(x+1,y)]
        c = index[T.point(x,y+1)]
        for dx,dy,i,j in [(0,0,b,c),(-1,0,a,c),(0,-1,a,b)]:
            e = len(ends)
            w = M+index[T.point(x+dx,y+dy)]
            ends.append((a,w))
            incident[a].append(e)
            incident[w].append(e)
            stars[i].append(e)
            stars[j].append(e)
    check(len(index)==M and all(len(v)==3 for v in incident), "triangles")
    check(len(set(chords))==len(chords)==M+1 and max(chords)<3*M, "chords")
    expansion = {e:{j:1} for j,e in enumerate(chords)}
    # Eliminate the remaining edges by leaf removal. Completion certifies
    # that the proposed basis actually spans. Check every residual equation.
    while len(expansion)<3*M:
        before = len(expansion)
        for face in incident:
            missing = [e for e in face if e not in expansion]
            if len(missing)!=1:
                continue
            row = Counter()
            for e in face:
                if e in expansion:
                    row.update(expansion[e])
            expansion[missing[0]] = {i:-v for i,v in row.items() if v}
        check(len(expansion)>before, "tree elimination stuck")
    for face in incident:
        residual = Counter()
        for e in face:
            residual.update(expansion[e])
        check(not any(residual.values()), "triangle sum")
    # For each color, selecting one chord in each disjoint crystal star gives
    # an explicit monomial that must still be available at degree q.
    witnesses = []
    for color in range(3):
        active = [stars[i] for p,i in index.items() if
                  (positions[p][0]-positions[p][1])%3==color]
        check(len(active)==T.q and len(set().union(*active))==6*T.q, "star separation")
        counts = Counter(f for star in active for e in star for f in ends[e])
        check(len(counts)==2*M and set(counts.values())=={2}, "crystal face count")
        witnesses.append(sum(1<<chords.index(next(e for e in star if e in chords))
                             for star in active))
    # Coefficient values are immaterial in a one-term equation over C.
    rows = {sum(1<<i for i in row) for row in expansion.values() if len(row)>1}
    return sorted(rows,key=lambda x:(x.bit_count(),x)),witnesses


def pairs(mask):
    while mask:
        x = mask & -mask
        mask -= x
        rest = mask
        while rest:
            y = rest & -rest
            rest -= y
            yield x|y


def extend(previous,n):
    def possible(w):
        t=w
        while t:
            bit=t&-t
            t-=bit
            if w^bit not in previous:
                return False
        return True
    return {v|1<<i for v in previous for i in range(v.bit_length(),n)
            if possible(v|1<<i)}


def eliminate(live, rows):
    # Squaring the expression for an edge gives a relation on all unordered
    # pairs in its support. Group surviving products by the remaining factor.
    while live:
        size=len(live)
        for row in rows:
            only={}
            for word in live:
                z=word & row
                if z and z&(z-1):
                    for pair in pairs(z):
                        tail=word^pair
                        only[tail]=0 if tail in only else word
            live.difference_update(only.values())
        if len(live)==size:
            break


def same_shape(T,other):
    # Try all triangular lattice rotations and reflections on generators.
    q,a,b,c = T.label()
    if q!=other.q:
        return False
    for sign in (False,True):
        x,y,u,v = (0,a,b,c) if sign else (a,0,c,b)
        for i in range(6):
            if other.contains(x,y) and other.contains(u,v):
                return True
            x,y,u,v = -y,x+y,-v,u+v
    return False


def run():
    pending = {T.code:T for q in (7,8,9) for T in tori(q) if T.lines()[0][0]>=5}
    total = len(pending)
    for code,chords in CHOICES:
        T = Torus(*code)
        check(code in pending, "unneeded representative")
        group = [key for key,S in pending.items() if same_shape(T,S)]
        rows, controls = forms(T,chords)
        live={0}
        for k in range(1,T.q+2):
            live = extend(live,len(chords))
            before=len(live)
            if 2<=k<=5:
                eliminate(live,[z for z in rows if z.bit_count()<=6])
            if k==T.q:
                check(all(w in live for w in controls), ("lost crystal",code))
            if k==T.q+1:
                eliminate(live,rows)
        print(f"  N={3*T.M:2}, {T.label()}, {len(group)} lattices, "
              f"{before:,} candidates in degree {T.q+1} -> {len(live)}.",flush=True)
        check(not live, ("inconclusive elimination",T.code))
        for key in group:
            del pending[key]
    check(not pending, ("uncovered lattices",pending))
    print(f"All {total} small lattices covered. All three crystal controls retained per shape.")


if __name__=='__main__':
    run()
