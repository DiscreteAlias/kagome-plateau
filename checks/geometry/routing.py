"""Compare routing with physical kernel support, using no polynomial decomposition."""
from collections import defaultdict
from itertools import combinations
from cuts import rank,require


def prepare(faces):
    incidences=defaultdict(list)
    for i,tri in enumerate(faces):
        for e in combinations(sorted(tri),2):
            incidences[e].append(i)
    endpoints=list(incidences.values())
    at=[[] for f in faces]
    for j,pair in enumerate(endpoints):
        require(len(pair) in (1,2),"invalid edge")
        for i in pair:
            at[i].append((j,pair[0]+pair[1]-i if len(pair)==2 else None))
    return endpoints,at


def enumerate_routes(at):
    # A path starts and ends at boundary half-edges. A cycle is simple.
    # Routes using exactly the same faces can be pooled by the available spins.
    choices=defaultdict(int)
    def visit(root,u,previous,seen,spins):
        for e,v in at[u]:
            if e==previous:
                continue
            enlarged=spins | (1<<e)
            if v==root:
                if root is not None:
                    require(seen.bit_count()%2==0,"odd cycle")
                else:
                    require(enlarged.bit_count()==seen.bit_count()+1,"path")
                choices[seen] |= enlarged
            elif v is not None and not seen>>v&1 and (root is None or v>root):
                visit(root,v,e,seen|1<<v,enlarged)
    for f,lines in enumerate(at):
        visit(f,f,None,1<<f,0)
        for e,v in lines:
            if v is None:
                visit(None,f,e,1<<f,1<<e)
    # Build all families by adding a disjoint route, one spin at a time.
    pool={0:{0}}
    for faces,spins in sorted(choices.items()):
        singles=[1<<i for i in range(spins.bit_length()) if spins>>i&1]
        for used,words in list(pool.items()):
            if faces&used:
                continue
            nxt=pool.setdefault(faces|used,set())
            for w in words:
                for e in singles:
                    nxt.add(e|w)
    return set().union(*pool.values())


def allowed(endpoints):
    masks=[sum(1<<v for v in adj) for adj in endpoints]
    def walk(start,used,word):
        yield word
        for i in range(start,len(masks)):
            if not masks[i]&used:
                yield from walk(i+1,used|masks[i],word|1<<i)
    return set(walk(0,0,0))


def check_support(faces):
    ends,at=prepare(faces)
    routes=enumerate_routes(at)
    words=allowed(ends)
    require(routes<=words,"overlapping routes")
    # Each column is a legal word. Its nonzero rows are all possible
    # single removals, indexed by (triangle, remaining configuration).
    def column(w):
        return {(f,w^(1<<i)):1 for i,adj in enumerate(ends) if w>>i&1 for f in adj}
    def dim(basis):
        return len(basis)-rank(column(w) for w in sorted(basis))
    inside=dim(routes)
    total=dim(words)
    require(total==inside,("non-routable amplitude",faces,inside,total))
    # Test the other direction directly, without assuming alternating signs.
    # A column with a unique pivot outside the span of all others is forced zero.
    # Compute the union of supports of fundamental null vectors by back substitution.
    from fractions import Fraction
    from annulus import insert
    rows=defaultdict(dict)
    for w in words:
        for row in column(w):
            rows[row][w]=1
    pivots={}
    for row in rows.values():
        insert(row,pivots)
    vals={}
    for w in sorted(words):
        if w not in pivots:
            vals[w]={w:1}
        else:
            val=defaultdict(int)
            for u,x in pivots[w].items():
                if u!=w:
                    for j,y in vals[u].items():
                        val[j]-=Fraction(x,pivots[w][w])*y
            vals[w]={j:y for j,y in val.items() if y}
    active={w for w,v in vals.items() if v}
    require(active==routes and len(words)-len(pivots)==total,("support",active^routes))
    return len(words),len(routes),total


def cells(width,height):
    for i in range(width):
        for j in range(height):
            b,c=(i+1,j),(i,j+1)
            yield ((i,j),b,c)
            yield (b,c,(i+1,j+1))


def run(full=False):
    directions=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    disks={"fan-"+str(m):[((0,0),directions[i],directions[(i+1)%6]) for i in range(m)]
           for m in range(1,7)}
    for w,h in [(2,1),(3,1),(2,2),(3,2)]:
        disks[f"{w}x{h}"]=list(cells(w,h))
    disks["clipped"]=list(cells(3,2))[1:-1]
    counts=[check_support(faces) for faces in disks.values()]
    n,r,k=map(sum,zip(*counts))
    require(n>r>k,"negative controls not exercised")
    # Check one annulus separately. Equality here is observed, not assumed
    # on other annuli. At degree five all forms annihilating h vanish.
    from annulus import Patch
    ann=check_support(Patch("11110",1).faces)
    print(f"Disk support: {len(disks)} patches, {n:,} words after pair exclusions. "
          f"{r:,} routable and {n-r:,} forced zero.")
    print(f"  Largest rectangle (12 faces): legal, routable, kernel dimension = {counts[-2]}.")


    print(f"  Single-strip annulus (10 faces), same comparison = {ann}.")


if __name__=='__main__':
    run()
