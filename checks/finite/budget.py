"""Independent deficit ledger. Period upper bounds are applied as lower bounds
on the multiplicities of zeros of a single binary form. All arithmetic is integral.
"""
import csv
from collections import Counter
from pathlib import Path
from torus import tori, check

fields = "q a b c r n d ell diameter component_lb B_star first_three_lengths post_component post_strict".split()
stages = ("lattices","s>=5","outside","preliminary","area","two lines",
          "mean","components","strict")


def ceil_div(x,y):
    return -((-x)//y)


def preliminary(lines, M, r, n):
    # If any cap hypothesis fails, stop and report it before using the area lemma.
    used = 0
    excuses = []
    for a,axis,x,y in lines:
        if a>r+1:
            break
        if n and (not axis or n>M//(2*a)):
            used += r+2-a
        else:
            used += max(0,r-a)
            excuses.append((x,y))
    if used > r:
        return False
    check(n>=2 and not excuses, ("uncovered exception", M,r,n,excuses))
    return True


def charge(lines, q, r, m, B=0, strict=False):
    # Total lower bound on multiplicities. No clipping at the budget.
    loss = 0
    for a,axis,x,y in lines:
        tax = max(a*B, int(strict and not axis))
        mean = ceil_div(3*q*r-3*m*a+tax,3*q)
        loss += max(0,r+2-a,mean)
    return loss


def run(out=None):
    counts = Counter()
    trace = []
    ledger = []
    labels = set()
    all_lines = params = raw = 0
    for q in range(7,128):
        for T in tori(q):
            M = T.M
            counts['lattices'] += 1
            L = T.lines()
            label = T.label()
            check(label not in labels, ("duplicate lattice",label))
            labels.add(label)
            all_lines += len(L)
            s,t = L[0][0],L[1][0]
            if s<5:
                continue
            counts['s>=5'] += 1
            if 3*(s+t)<=2*q:
                continue
            counts['outside'] += 1
            raw += q+1
            # Enumerate n upwards, and for d use the unrearranged area inequality.
            for n in range(max(0,q+1-s-t),q+1):
                r = q+1-n
                params += 1
                if not preliminary(L,M,r,n):
                    continue
                counts['preliminary'] += 1
                for ell in range(2,n+1):
                    d,m = n-ell,q-ell
                    if 6*ell+18*d>6*q:
                        continue
                    counts['area'] += 1
                    if (s+t)*m < r*q:
                        continue
                    counts['two lines'] += 1
                    base = charge(L,q,r,m)
                    if base>r:
                        continue
                    counts['mean'] += 1
                    D = T.diameter()
                    check(D>2, ("diameter",label))
                    c0 = next(c for c in range(1,d+2) if (c-1)*(D-2)>=d)
                    B = max(0,c0-ell//3)
                    after = charge(L,q,r,m,B)
                    final = charge(L,q,r,m,B,True)
                    ok = c0<=ell and after<=r
                    remains = ok and final<=r
                    counts['components'] += ok
                    counts['strict'] += remains
                    triple = ' '.join(str(i[0]) for i in L[:3])
                    trace.append((*label,r,n,d,ell,D,c0,B,triple,int(ok),int(remains)))
                    ledger.append((*label,*T.code,r,d,m,base,c0,ell,B,after,final,
                                   'components' if c0>ell else
                                   'charge' if after>r else 'strict' if final>r else 'survivor'))
    trace.sort()
    ledger.sort()
    if out is not None:
        out = Path(out)
        out.mkdir(exist_ok=True,parents=True)
        for filename,header,entries in [
                ('trace.csv',fields,trace),
                ('ledger.csv','q a b c g h u v r d m basic c0 ell B component strict rejected_by'.split(),ledger)]:
            with (out/filename).open('w',newline='') as f:
                w=csv.writer(f,lineterminator='\n')
                w.writerow(header)
                w.writerows(entries)
    print(f"Primitive lines through radius M across all lattices = {all_lines:,}")
    print(f"Distinct Hermite labels = {len(labels):,}. Values of r: {raw:,} before and {params:,} after r <= s+t.")
    for key in stages:
        print(f"  {key:16s} {counts[key]:>8,}")
    print("Rejections after the mean test:",dict(sorted(Counter(y[-1] for y in ledger).items())))
    expected = Path(__file__).resolve().parent/'reference'/'original-trace.csv'
    with expected.open(newline='') as src:
        rows=csv.reader(src)
        check(next(rows)==fields,"reference header")
        original=Counter(tuple(row) for row in rows)
    fresh=Counter(tuple(map(str,y)) for y in trace)
    check(fresh==original,("trace mismatch",fresh-original,original-fresh))
    print(f"Reference matched as a multiset: {sum(original.values())} rows, {len(fields)} columns.")
    check(counts["strict"]==0,("survivors",ledger))
    check(tuple(counts[k] for k in stages)==(13247,12161,814,15653,110059,5474,70,7,0),
          ("stage discrepancy", counts))
    return counts


if __name__=="__main__":
    run('results')
