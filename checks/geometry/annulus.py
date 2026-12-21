"""Independent combinatorial and square-free algebra checks on annuli."""
from collections import defaultdict, deque
from itertools import combinations, product
from math import gcd
from cuts import closure, predicted, require


def edge(a,b):
    return tuple(sorted((a,b)))


class Patch:
    # One staircase per row. Letter 1 means e1, 0 means e2.
    def __init__(self,steps,layers):
        self.steps=steps
        self.s=s=len(steps)
        self.layers=layers
        self.n=n=s*(layers+1)
        self.rims=[[edge(j*s+i,j*s+(i+1)%s) for i in range(s)] for j in (0,layers)]
        self.faces=[]
        self.cells=[]
        self.edges=defaultdict(list)
        self.star=[0]*n
        self.neighbors=[set() for _ in range(n)]
        for j in range(layers):
            for i,letter in enumerate(steps):
                a,b=s*j+i,s*j+(i+1)%s
                c,d=a+s,b+s
                self.cells.append((a,b,c,d))
                pair=[(a,b,d),(a,c,d)] if letter=='1' else [(a,b,c),(b,c,d)]
                for tri in pair:
                    f=len(self.faces)
                    self.faces.append(tri)
                    for u in tri:
                        self.star[u]|=1<<f
                    for u,v in combinations(tri,2):
                        self.edges[edge(u,v)].append(f)
                        self.neighbors[u].add(v)
                        self.neighbors[v].add(u)
        require({e for e,fs in self.edges.items() if len(fs)==1}==set(sum(self.rims,[])), "rims")
        require(all(1<=len(x)<=2 for x in self.edges.values()), "edge incidence")
        require(len(self.edges)==s*(3*layers+1) and len(self.faces)==2*s*layers, "Euler")
        require(all(m.bit_count()==6 for m in self.star[s:-s]), "interior degrees")

    def packing(self):
        # Independent vertices by disjoint sets of incident faces.
        def extend(v,chosen,used):
            yield chosen,used
            for i in range(v,self.n):
                if not self.star[i]&used:
                    yield from extend(i+1,chosen+(i,),used|self.star[i])
        return extend(0,(),0)

    def cross_path(self,used):
        # Dual path of unused faces joining the two rims.
        end={self.edges[e][0]:e for e in self.rims[1]}
        seen=set()
        todo=deque()
        for e in self.rims[0]:
            f=self.edges[e][0]
            if not used>>f&1:
                todo.append((f,[e]))
                seen.add(f)
        while todo:
            f,path=todo.popleft()
            if f in end:
                return path+[end[f]]
            for e in combinations(self.faces[f],2):
                e=edge(*e)
                for g in self.edges[e]:
                    if g not in seen and not used>>g&1:
                        seen.add(g)
                        todo.append((g,path+[e]))
        return None


def bits(n,k):
    for index in combinations(range(n),k):
        yield sum(1<<i for i in index)


def forms(patch):
    # Basis edges: first row, then rungs. Choose signs along increasing
    # column and row respectively. A diagonal can point in either direction.
    s=patch.s
    h=[{i:1} for i in range(s)]
    out={}
    for i,e in enumerate(patch.rims[0]):
        out[e]=h[i]
    for j in range(patch.layers):
        nxt=[]
        for i,letter in enumerate(patch.steps):
            a,b,c,d=patch.cells[j*s+i]
            out[edge(a,c)]={c:1}
            out[edge(a,d) if letter=='1' else edge(b,c)]=h[i]|({d:1} if letter=='1' else {c:-1})
            top=h[i]|{c:-1,d:1}
            out[edge(c,d)]=top
            nxt.append(top)
        h=nxt
    require(out.keys()==patch.edges.keys(), "basis support")
    # Every face has a signed linear dependence, independently tested.
    for tri in patch.faces:
        lines=[out[edge(*e)] for e in combinations(tri,2)]
        require(any(all(lines[0].get(i,0)+u*lines[1].get(i,0)+v*lines[2].get(i,0)==0
                        for i in range(patch.n)) for u,v in product((-1,1),repeat=2)), "face")
    return out


def insert(row,pivots):
    # Integer row operations preserve rank over Q. Large indices pivot first.
    while row:
        p=max(row)
        if p not in pivots:
            g=gcd(*row.values())
            if row[p]<0:
                g=-g
            pivots[p]={k:v//g for k,v in row.items()}
            return
        old=pivots[p]
        a,b=row[p],old[p]
        if b!=1:
            row={k:v*b for k,v in row.items()}
        for key,v in old.items():
            x=row.get(key,0)-a*v
            if x:
                row[key]=x
            else:
                row.pop(key,None)


def quotient(steps,layers):
    # Compute R and the positive-period filtration directly. All coefficients
    # are integers. Stop after the first zero component since R is generated in degree 1.
    from math import comb
    p=Patch(steps,layers)
    s,n=p.s,p.n
    forms_by_size=sorted(forms(p).values(), key=len)
    relations=[[(1<<i|1<<j, form[i]*form[j]) for i,j in combinations(form,2)]
               for form in forms_by_size if len(form)>=2]
    # A separate prediction for R/(h), using the metric on all vertices.
    dist=closure([[0 if i==j else (1 if j in p.neighbors[i] else n)
                   for j in range(n)] for i in range(n)])
    dims=predicted(dist)
    result=[]
    for k in range(n+1):
        pivots={}
        if k>=2:
            tails=list(bits(n,k-2))
            for rel in relations:
                for tail in tails:
                    insert({tail|e:x for e,x in rel if not tail&e},pivots)
        total=comb(n,k)-len(pivots)
        levels=[total]+[0]*min(s,k)
        if total:
            # Images for higher powers of the period are nested inside lower powers.
            for r in range(min(s,k),0,-1):
                part=list(bits(s,r))
                for tail in bits(n,k-r):
                    insert({tail|e:1 for e in part if not tail&e},pivots)
                levels[r]=len(pivots)-comb(n,k)+total
                # A drop means that a functional exists with maximal period
                # degree exactly r. A nonzero image alone would only certify >= r.
                if levels[r] > (levels[r+1] if r+1<len(levels) else 0):
                    require(30*k<=10*s*layers-6*layers+24*s+30*r,
                            ("annular estimate",steps,layers,k,r))
        require(total-(levels[1] if k else 0)==dims[k], ("period quotient",steps,layers,k,levels,dims))
        result.append(tuple(levels))
        if not total:
            require(max(dims)<k, "unseen terms")
            break
    return result



def has_winding(p, marks):
    # Is there a noncontractible walk using only edges incident to marks?
    # Test exactness of lifted horizontal increments on each component.
    lifted={}
    for root in range(p.n):
        if root in lifted:
            continue
        lifted[root]=0
        todo=[root]
        while todo:
            u=todo.pop()
            for v in p.neighbors[u]:
                if (u not in marks and v not in marks):
                    continue
                j=(v-u)%p.s
                require(j in (0,1,p.s-1), "not a unit step")
                h=lifted[u]+(j if j<=1 else -1)
                if v in lifted:
                    if lifted[v]!=h:
                        return True
                else:
                    lifted[v]=h
                    todo.append(v)
    return False


def short_cycles(p):
    # Simple dual cycles of length <=8. The least face is the unique start.
    adj=[set() for f in p.faces]
    for fs in p.edges.values():
        if len(fs)==2:
            u,v=fs
            adj[u].add(v)
            adj[v].add(u)
    def walk(path):
        for v in adj[path[-1]]:
            if v==path[0] and len(path)>=3 and path[1]<path[-1]:
                yield path
            if v>path[0] and v not in path and len(path)<8:
                yield from walk(path+[v])
    for v in range(len(adj)):
        yield from walk([v])


def cylinder_tests():
    cases=eligible=sharp=shapes=cycles=0
    for s in range(5,13):
        for a in range(s+1):
            if (2*a-s)%3:
                continue
            steps='1'*a+'0'*(s-a)
            p=Patch(steps,1)
            shapes+=1
            for marks,used in p.packing():
                cases+=1
                winding=has_winding(p,marks)
                crossover=p.cross_path(used)
                require(winding==(crossover is None),("dual disagreement",steps,marks))
                if winding:
                    continue
                eligible+=1
                free=[j for j in range(2*s) if not used>>j&1]
                require({j%2 for j in free}=={0,1} and len(free)>=3, ("strip",steps,marks))
                sharp+=len(free)==3
            deep=Patch(steps,4)
            for path in short_cycles(deep):
                require(len(path)==6 and sum(1<<i for i in path) in deep.star, ("short loop",steps))
                cycles+=1
    print(f"Strips: {shapes} compatible staircase vectors, {cases:,} independent markings.")
    print(f"  {eligible:,} avoid marked winding. {sharp:,} attain exactly three untouched faces.")
    print(f"  {cycles:,} simple dual cycles of length at most eight on four-strip patches, all elementary.")
    for steps in ('111','1100'):
        p=Patch(steps,1)
        require(any(len(path)==2*p.s and sum(1<<i for i in path) not in p.star
                    for path in short_cycles(p)), "short cylinder negative control")
    p=Patch('11110',1)
    used=p.star[0] | p.star[2]
    require(not has_winding(p,(0,2)) and used.bit_count()==7 and
            p.cross_path(used)==[(3,4),(3,9),(8,9)], "sharp example")
    two=Patch('11110',2)
    marks=(0,2,10,13)
    require(sum(two.star[i].bit_count() for i in marks)==
            (two.star[0]|two.star[2]|two.star[10]|two.star[13]).bit_count(),"mark conflict")
    require(not has_winding(p,(0,2)) and not has_winding(p,(5,8))
            and has_winding(two,marks),"winding across strips")
    cycle=[0,1,2,8,13,14,10,5,0]
    pairs=list(zip(cycle,cycle[1:]))
    require(all(v in two.neighbors[u] and (u in marks or v in marks) for u,v in pairs)
            and sum((v-u+2)%5-2 for u,v in pairs)==5,"marked cycle")
    print("  Two individual winding checks can miss a cycle spanning both strips.")
    print("  s=3 admits a winding six-cycle and s=4 a winding eight-cycle.")


def boundaries():
    count=inside=0
    for steps in ('11110','111111','111000'):
        p=Patch(steps,2)
        edgeinfo=[]
        for e,faces in p.edges.items():
            edgeinfo.append((e[0],e[1],sum(1<<x for x in faces),len(faces)==1))
        for mask in range(2,1<<p.n,2):
            hit=boundary=0
            count+=1
            for u,v,faces,rim in edgeinfo:
                if (mask>>u ^ mask>>v)&1:
                    hit |= faces
                    boundary+=rim
            if boundary:
                require(boundary%2==0 and hit.bit_count()>=boundary,"rim charge")
            else:
                inside+=1
                if hit.bit_count()<10:
                    require(hit.bit_count()==6 and
                            min(mask.bit_count(),p.n-mask.bit_count())==1,"interior cut")
    print(f"Cuts on two-strip patches: {count:,} cuts up to complements, {inside} avoid both rims.")


def examples():
    # Independent cocycles, one per column, through two consecutive strips.
    # Signs alternate on the dual path. Directly check the spin equations.
    p=Patch("11110",2)
    factors=[]
    for i in range(p.s):
        path=[p.rims[0][i]]
        for j in range(2):
            a,b,c,d=p.cells[i+p.s*j]
            path.extend([edge(a,d) if p.steps[i]=='1' else edge(b,c),edge(c,d)])
        factors.append({e:(-1)**k for k,e in enumerate(path)})
    require(len(set().union(*(set(row) for row in factors)))==sum(map(len,factors)),
            "shared spin")
    for tri in p.faces:
        edges=[edge(*e) for e in combinations(tri,2)]
        require(sum(any(e in row for e in edges) for row in factors)==1, "shared face")
        require(all(sum(row.get(e,0) for e in edges)==0 for row in factors),"uncancelled face")
    period=[sum(row.get(e,0)*(1 if step=="1" else -1)
                for e,step in zip(p.rims[0],p.steps)) for row in factors]
    require(all(abs(x)==1 for x in period), "period")
    print("Boundary control: five disjoint crossing modes on 20 faces give 6k=30 and period degree 5.")


def run(full=False):
    cylinder_tests()
    examples()
    boundaries()
    for steps,layers in [('11110',1),('111111',1),('111000',1),('11110',2)]+(
            [('111000',2),('111111',2)] if full else []):
        rows=quotient(steps,layers)
        print(f"{steps} x {layers}: dim R {[r[0] for r in rows]}, "
              f"dim hR {[r[1] if len(r)>1 else 0 for r in rows]}",flush=True)


if __name__=='__main__':
    import sys
    run("--full" in sys.argv)

