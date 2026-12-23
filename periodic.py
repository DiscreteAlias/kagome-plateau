"""Brute-force checks of the tensor product on whole tori, including periodic seams."""
from collections import Counter
from fractions import Fraction as Fr
from itertools import combinations, product
from lattice import A, add, twice, ring, mod, require, graph, cluster

def pauli():
    # All columns on a triangle. z=+1 for up. Y|z> = i z |-z>.
    # 4 times the local operator above the polarized state, half the field per face.
    for delta in (Fr(-1,2),0,1,17):
        for s in range(8):
            z=[1-2*((s>>i)&1) for i in range(3)]
            col=Counter()
            for i,j in combinations(range(3),2):
                col[s]+=delta*(z[i]*z[j]-1)
                col[s^(1<<i)^(1<<j)]+=1-z[i]*z[j]
            col[s]+=(1+2*delta)*sum(1-x for x in z)
            k=s.bit_count()
            for t in range(8):
                # At -1/2 the 1- and 2-spin blocks are 2 times all ones.
                base=2 if t.bit_count()==k and k in (1,2) else 0
                slope=4*(k*(k-1)//2) if s==t else 0
                require(col[t]==base+(delta+Fr(1,2))*slope,'Pauli blocks')

def placements(L,mode):
    palette={c for c in product(range(L),repeat=2) if (c[0]-c[1])%3==0}
    blocks={a:{mod(add(a,x),L) for x in A} for a in palette}
    q=len(palette)
    require(3*q==L*L and all(len(v)==4 and v<=palette for v in blocks.values()),'palette')
    if mode=='one':
        anchors=[(0,0)]
    elif mode=='tile':
        require(L%6==0,'tile requires 6 dividing L')
        anchors=[p for p in sorted(palette) if p[0]%2==p[1]%2==0]
        require(4*len(anchors)==q,'exact tiling')
    else:
        occupied=set()
        anchors=[]
        for a in sorted(palette,key=lambda p:(p[0]+2*p[1],p),reverse=True):
            if occupied.isdisjoint(blocks[a]):
                anchors.append(a)
                occupied.update(blocks[a])
        require(9*len(anchors)>=q and all(v&occupied for v in blocks.values()),'packing')
    chosen=set().union(*(blocks[a] for a in anchors))
    require(len(chosen)==4*len(anchors),'overlap between centers')
    return anchors, sorted(palette-chosen)

def layout(L,G,mode,rotation=0,shift=(0,0),bad=False):
    faces,edges,nb=G
    cl,links,ext,parts=cluster()
    anchors,rest=placements(L,mode)
    q=L*L//3
    if bad:
        # Replace a legitimate interstitial by one also touching a background ring.
        rs={mod(p,2*L) for p in cl[:24]}
        x=min(p for p,v in nb.items() if p not in rs and len(v&rs)==2)
        cl=cl[:-1]+(x,)
    def move(p):
        a,b=p
        for _ in range(rotation):
            a,b=-b,a+b
        return mod(add((a,b),twice(shift)),2*L)
    where={}
    for group,c in enumerate(anchors+rest):
        typ=int(group<len(anchors))
        piece=cl if typ else ring((0,0))
        for i,p in enumerate(piece):
            x=move(add(twice(c),p))
            require(x in nb and x not in where,'spin collision')
            where[x]=(group,typ,i)
    # Verify every triangle of the full torus, including all sites outside clusters.
    for f in faces:
        members=[where[p] for p in f if p in where]
        require(len({g for g,t,i in members})==1,'two owners on one triangle')
        require(len(members) in (2,3),'triangle support')
    inside,outer,empty=Counter(),Counter(),0
    for p,r in edges:
        s=[where[b] for b in (p,r) if b in where]
        if len(s)==2:
            (a,t,i),(b,u,j)=s
            require(a==b and t==u,'bond connects two active factors')
            inside[t,min(i,j),max(i,j)]+=1
        elif s:
            a,t,i=s[0]
            outer[t,i]+=1
        else:
            empty+=1
    m=len(anchors)
    require(sum(inside.values())==44*m+6*len(rest),'inside bond count')
    require(sum(outer.values())==28*m+12*len(rest) and empty==0,'outside bond count')
    require(all(inside[1,i,j]==m for i,j in links),'cluster edges')
    require(all(outer[1,i]==m*c for i,c in enumerate(ext)),'cluster exits')
    counts=Counter((t,i) for g,t,i in where.values())
    return m, q, len(nb), counts, inside, outer, empty

def raw_energy(data,ring_data,trial):
    m,q,V,counts,inside,outer,empty=data
    # Sum absolute 4*<Sx Sx + Sy Sy>, 4*<Sz Sz> and 2*<Sz> over the torus.
    # These are normalized one- and two-site expectations. Frozen spins have z=1.
    stats=(ring_data,trial)
    xy,zz,z=Fr(0),Fr(empty),Fr(V-sum(counts.values()))
    for (t,i),mult in counts.items():
        a=stats[t]
        z+=mult*(1-Fr(2*a['pop'][i],a['norm']))
    for (t,i,j),mult in inside.items():
        a=stats[t]
        u,h2=a['tables'][i,j]
        xy+=mult*Fr(2*h2,a['norm'])
        zz+=mult*(1-Fr(2*u,a['norm']))
    for (t,i),mult in outer.items():
        a=stats[t]
        zz+=mult*(1-Fr(2*a['pop'][i],a['norm']))
    require(z==V-2*(q+m),'total magnetization')
    # Each side is affine in (Delta,mu). Three noncollinear points suffice.
    for delta,mu in [(0,0),(1,0),(0,1),(Fr(-4999,10000),Fr(1,12)),(10**6,Fr(7,23))]:
        h=1+2*delta-mu
        energy=(xy+delta*zz)/4-h*z/2
        line=Fr(V,2)*(delta-h)-mu*q
        eps=Fr(trial['base']+delta*trial['pair'],trial['norm'])
        require(energy-line==m*(eps-mu),'absolute energy vs crystal line')
        if mu>eps and m*9>=q:
            require((energy-line)/V<=-(mu-eps)/81,'bulk inequality')

def tests(ring_stats,trials):
    pauli()
    print('PASS  Direct Pauli blocks on all eight triangle columns')
    try:
        layout(9,graph(9),'one',bad=True)
    except ValueError as problem:
        require(str(problem)=='two owners on one triangle','unexpected failure control')
    else:
        raise ValueError('escaped exposed bridge mutation')
    print('PASS  Exposed interstitial mutation rejected')
    cases=0
    for L in range(9,76,3):
        G=graph(L)
        modes=['one','greedy']+(['tile'] if L%6==0 else [])
        for mode in modes:
            for turn in (range(6) if L in (9,12,15,18) else [L//3%6]):
                data=layout(L,G,mode,turn,(L-1,(turn+2)%L))
                for trial in trials:
                    raw_energy(data,ring_stats,trial)
                cases+=1
    print('PASS ',cases,'layouts on L=9,12,...,75 |',cases*len(trials)*5,
          'absolute energy comparisons')
