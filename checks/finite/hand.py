"""Check the short tables, independently generate the short-basis charts and
compare their lattice labels to the cyclic-quotient parametrization."""
from fractions import Fraction as F
from itertools import product
from math import ceil,floor,gcd
from collections import Counter
from torus import check, rho

# q, lengths of distinct lines, expected sums of deficits for increasing r.
# The code derives the r interval, computes the sums and checks each row.
TABLE = [
 (7,(5,5,5),(6,)),
 (8,(5,5,6),(5,)),
 (9,(5,6,7,8),(7,8)),
 (9,(6,6,6),(6,6)),
 (10,(5,6,7),(8,)),
 (11,(5,7,8,9),(9,8)),
 (12,(5,8,8,9),()),
 (12,(6,6,9,9),()),
 (12,(6,7,8,10),(9,10)),
 (13,(5,8,9),(8,10)),
 (13,(7,7,7),()),
 (14,(5,9,10,10),(10,)),
 (15,(6,9,9),(11,)),
 (16,(5,10,11,12,12),(14,))]


def charges():
    left=[]
    tests=0
    for q,lengths,expected in TABLE:
        k=len(lengths)
        H=F(sum(lengths),k-1)
        low=ceil(13*H/(9*H-6*q))
        high=floor((3*q-8)*H/(3*q))
        losses=[]
        for r in range(low,high+1):
            m=min(q-2,3*(r-1)//2)
            def budget(mass):
                return sum(r-min(r,a-2,(3*mass-2)*a//(3*q)) for a in lengths)
            tests+=1
            losses.append(budget(m))
            if budget(m)<=r:
                check(budget(m-1)>r, "smaller m")
                left.append((q,lengths,r,q-m,m+1-r))
        check(tuple(losses)==expected,(q,lengths,losses))
    check(left==[(8,(5,5,6),5,2,2),(9,(6,6,6),6,2,2)],left)
    print(f"  {len(TABLE)} length rows, {tests} integer budgets, two ties with ell=d=2.")


def charts(q):
    # Complete a shortest w=(x,s-x) with x>=s-x>=0 to a basis of area 3q.
    # h is the coordinate sum of the second vector in the interval [0,s).
    s=5
    while s*s<=4*q:
        for x in range((s+1)//2,s+1):
            if (2*x-s)%3:
                continue
            y=s-x
            for h in range(s):
                u,rem=divmod(x*h-3*q,s)
                v=h-u
                if rem or (u-v)%3 or min(rho(u,v),rho(u-x,v-y))<s:
                    continue
                yield (x,y),(u,v)
        s+=1


def labels(q,w,z):
    # Apply all rotations and reflections. Compute ambient coordinates only
    # for the final coverage comparison. Equal labels count just once.
    for x,y,u,v in [(*w,*z),(w[1],w[0],z[1],z[0])]:
        for _ in range(6):
            b=gcd(y,v)
            a=3*q//b
            if v:
                i=pow(y//b,-1,abs(v//b))
                j=(b-i*y)//v
            else:
                i,j=b//y,0
            c=(i*x+j*u)%a
            check(a*b==3*q and (x-c*(y//b))%a==0 and (u-c*(v//b))%a==0,
                  ("report label",x,y,u,v))
            yield q,a,b,c
            x,y,u,v=-y,x+y,-v,u+v


def chart_check(bound=127):
    cases={(q,L) for q,L,_ in TABLE}
    found=set()
    all_labels={}
    counts=Counter()
    for q in range(7,bound+1):
        Z=F(2*q,3)+F(13*q,9*q-24)
        N=F(3*q,4)+1
        for w,z in charts(q):
            x,y=w
            u,v=z
            s=x+y
            others=[]
            for j in (-2,-1,0,1,2):
                a,b=u+j*x,v+j*y
                others.append((rho(a,b),a*b*(a+b)!=0))
            others.sort()
            t=others[0][0]
            check(t<F(2*q,3)+1 and t>=s, ("second length",q,w,z))
            for key in labels(q,w,z):
                check(all_labels.setdefault(key,(s,t))==(s,t),key)
            # Select w and at most four of the explicitly displayed directions.
            choices=[]
            for k in (3,4,5):
                L=(s,)+tuple(a for a,_ in others[:k-1])
                H=F(sum(L),k-1)
                nonaxial=int(x*y!=0)+sum(v for a,v in others[:k-1])
                choices.append((H,L,nonaxial))
            H,L,number=min(choices)
            if H<Z and H<N:
                counts["inequality"]+=1
            else:
                check((q,L) in cases and H<q+1 and H-F(2*number,len(L)-1)<N,
                      ("exceptional lengths",q,w,z,L,H,number))
                check(number>=2,(q,L,number))
                counts["table"]+=1
                found.add((q,L))
    check(cases==found, cases^found)
    print(f"  {sum(counts.values()):,} reduced basis charts through q={bound}. "
          f"{counts['table']} use the short table.")
    return all_labels


def check_ties():
    ball=[(x,y) for x,y in product(range(-3,4),repeat=2) if rho(x,y)<=3]
    check(len({(x-4*y)%24 for x,y in ball})==24,"q=8")
    check(len({(x%3,y%3,(x-y)%9) for x,y in ball})==27,"q=9")
    print("  Balls of radius three meet all 24 and 27 cosets in the tied cases.")



def verify_printed():
    """Check every numerical column of the actual table in Appendix A of the manuscript."""
    from pathlib import Path
    s=(Path(__file__).resolve().parents[2]/'paper'/'kagome-79.tex').read_text(encoding='utf-8')
    rows=s.split(r'$D(r)$\\ \midrule')[1].split(r'\bottomrule')[0].strip().splitlines()
    check(len(rows)==len(TABLE),"length table has wrong number of rows")
    for index,(row,(q,L,D)) in enumerate(zip(rows,TABLE),1):
        cleaned=row.replace(r'\textbf{','').replace('}','').replace('$','').replace('\\','')
        i,qq,ls,H,rs,ds=cleaned.split('&')
        H=F(H)
        check((int(i),int(qq),tuple(map(int,ls.split(','))))==(index,q,L),"length label")
        check(H==F(sum(L),len(L)-1),"printed H")
        ok=tuple(r for r in range(1,q+1)
                 if (3*min(F(3*(r-1),2),q-2)-2)*H >= 3*q*r)
        check((() if rs=='none' else tuple(map(int,rs.split(','))))==ok, ("printed r",i))
        check((() if ds=='---' else tuple(map(int,ds.split(','))))==D, ("printed deficit",i))
    print("  Every column of the 14-row table in the LaTeX source agrees.")


def tails():
    # Each upper bound is at most constant + slope*q past its endpoint.
    # The lower bound Z is convex, so these two comparisons suffice.
    tests=[(16,6,F(3,8)),(21,F(15,2),F(3,8)),(19,6,F(3,7)),
           (18,F(9,2),F(1,2)),(16,6,F(3,8)),(24,3,F(1,2)),(21,3,F(3,5)),
           (21,F(15,2),F(1,3)),(25,9,F(1,3))]
    for q,b,a in tests:
        Z=F(2*q,3)+F(13*q,9*q-24)
        check(Z>b+a*q and F(2,3)-F(312,(9*q-24)**2)>a, ("tail",q,b,a))
    check(F(50,3)+F(13,9)>F(35,2) and F(2,3)>F(7,20),"square root")
    print("  Endpoint and slope inequalities for all large-size branches passed.")



def run():
    charges()
    verify_printed()
    tails()
    check_ties()
    return chart_check()


if __name__=="__main__":
    run()
