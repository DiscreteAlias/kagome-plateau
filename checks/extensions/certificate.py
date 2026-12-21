"""Standalone exact tests of two 72-spin states. Only the two CSVs are inputs.
No rank computation or imported construction code. The CSV contains the nonzero
amplitudes on subsets of the listed chords. Omitted chord words have amplitude 0.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import csv,sys

def verify(path,g,h,u,v,chords,probe):
    k=len(probe)
    def pos(x,y):
        return (x%g*g+y%g)*h+(u*(x//g)+v*(y//g))%h
    inc=[set() for _ in range(48)]
    ends={}
    for i in range(24):
        # Invert the label. Replacing a lift by a period leaves all labels fixed.
        x,y=next((x,y)for x in range(24)for y in range(24) if pos(x,y)==i)
        for j,(a,b) in enumerate(((0,0),(-1,0),(0,-1))):
            e=3*i+j
            q=24+pos(x+a,y+b)
            ends[e]=(i,q)
            inc[i].add(e);inc[q].add(e)
    if any(len(f)!=3 for f in inc):raise ArithmeticError('incidence')
    # Express every physical spin as an integral linear combination of chords
    # by solving a face equation with exactly one unknown at a time.
    forms={e:{e:1} for e in chords}
    if len(forms)!=25:raise ArithmeticError('basis size')
    while len(forms)<72:
        prev=len(forms)
        for face in inc:
            todo=face-forms.keys()
            if len(todo)==1:
                missing=todo.pop()
                forms[missing]={j:-sum(forms[e].get(j,0) for e in face-{missing})for j in chords}
        if len(forms)==prev:raise ArithmeticError('tree did not eliminate')
    for face in inc:
        for j in chords:
            if sum(forms[e].get(j,0) for e in face):raise ArithmeticError('face sum')
    with path.open() as f:
        r=csv.reader(f);next(r)
        values={}
        for row in r:
            a,*w=map(int,row)
            if (len(w)!=k or len(set(w))!=k or not set(w)<=set(chords)
                    or w!=sorted(w) or tuple(w) in values or not a):
                raise ArithmeticError('bad coordinate')
            values[tuple(w)]=a
    if not values.get(probe):raise ArithmeticError('probe vanished')
    # For each pair of slots, group the evaluation of f(e,e,tail)
    # by tail. Repeated chords are zero by definition. Dropping the
    # common factor two is legitimate in characteristic zero.
    pairs=defaultdict(list)
    for word,a in values.items():
        for i,j in combinations(word,2):
            tail=tuple(t for t in word if t!=i and t!=j)
            pairs[i,j].append((tail,a))
    for form in forms.values():
        sums=defaultdict(int)
        for (i,j),terms in pairs.items():
            coef=form.get(i,0)*form.get(j,0)
            if coef:
                for tail,a in terms:sums[tail]+=coef*a
        if any(sums.values()):raise ArithmeticError('nonzero spin square')
    # Could k disjoint simple loops carry the k specified edges?
    # Each would have to avoid every endpoint of the other forced edges.
    graph=[set() for i in range(48)]
    for a,b in ends.values():graph[a].add(b);graph[b].add(a)
    reserved={a for e in probe for a in ends[e]}
    if len(reserved)!=2*k:raise ArithmeticError('overlap')
    # The graph is simple bipartite. Rule out length four explicitly.
    if any(len(x&y)>1 for x,y in combinations(graph,2)):raise ArithmeticError('girth')
    options=[]
    for e in probe:
        a,b=ends[e]
        result=set()
        def close(p,used):
            if p!=b and a in graph[p]:
                if len(used)<6:raise ArithmeticError('short cycle')
                result.add(frozenset(used))
            if len(used)<48-6*(k-1):
                for z in graph[p]-reserved-used:close(z,used|{z})
        close(b,{a,b})
        options.append(result)
    options.sort(key=len)
    def cover(i,occupied):
        if i==k:return True
        return any(cover(i+1,occupied|cycle) for cycle in options[i] if not cycle&occupied)
    if cover(0,set()):raise ArithmeticError('probe has a loop cover')
    print(path.name,len(values),'nonzero coordinates. All face and square equations hold.')
    print('Probe',probe,'amplitude',values[probe],'has no disjoint loop cover.')
    print('Candidate vertex sets through the individual edges, sorted',list(map(len,options)))

def main(folder):
    verify(folder/'outside-loops-s4.csv',2,6,1,-1,
           (4,5,6,9,10,16,17,19,22,27,29,30,31,35,38,40,42,44,45,49,55,56,60,64,68),
           (4,6,9,16,19,22,30))
    verify(folder/'outside-loops-s5.csv',1,24,1,20,
           (10,11,15,18,21,23,27,30,32,33,34,36,39,41,42,43,45,51,53,54,57,65,67,68,71),
           (10,15,18,21,39,45))
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent/'records')

