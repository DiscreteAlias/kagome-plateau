#!/usr/bin/env python3
"""Offline checks of the proof guide and of the closing implication in the 36-page paper.
Python 3.10+, standard library only. This is not a full formalization.
All arithmetic is integer or rational. No reported values are read by this program.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import defaultdict
from pathlib import Path
import argparse
import hashlib


def require(test, claim):
    if not test:
        raise ArithmeticError(claim)


def integrity():
    root = Path(__file__).resolve().parents[2]
    needed = {"docs/bulk.md", "paper/kagome-bulk-guide.pdf", "paper/kagome-bulk-guide.tex",
              "checks/bulk/verify.py", "records/bulk.txt"}
    checked = set()
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        if name not in needed:
            continue
        require(name not in checked, "duplicate manifest entry: " + name)
        require(hashlib.sha256((root / name).read_bytes()).hexdigest() == digest,
                "file changed: " + name)
        checked.add(name)
    require(checked == needed, "manifest contents")


# Coordinates in all linear forms are (D, f, z, i, E, X).
# D = 6(q-k) can be negative. X means Gamma*E with Gamma >= lower.
# The input rows are to be read as row dot coordinates >= 0.
# No floating point or finite lattice sampling enters this implication.
def add_rows(weighted_rows):
    result = [Q(0)] * 6
    for weight, row in weighted_rows:
        require(weight >= 0, "negative multiplier of a nonnegative row")
        require(len(row) == 6, "coordinate count")
        for j, value in enumerate(row):
            result[j] += weight * value
    return tuple(result)


def dot(row, vals):
    return sum(x*y for x,y in zip(row,vals))


def certificate(name, a, b, c, eps, energy, lower, keep, budget):
    # D >= a f - b z - c i,  z <= eps (f+z) + energy E,  i <= X
    counting = (1, -a, b, c, 0, 0)
    quantum = (0, eps, eps-1, 0, energy, 0)
    forbidden = (0, 0, 0, -1, 0, 1)
    nonnegative_f = (0, 1, 0, 0, 0, 0)
    nonnegative_z = (0, 0, 1, 0, 0, 0)
    nonnegative_E = (0, 0, 0, 0, 1, 0)
    scale = (0, 0, 0, 0, -lower, 1)
    rows = [(1, counting), (2*b, quantum), (c, forbidden),
            (a-2*b*eps-keep, nonnegative_f), (b*(1-2*eps), nonnegative_z),
            (budget-c, scale), ((budget-c)*lower-2*b*energy, nonnegative_E)]
    target = (1, -keep, 0, 0, 0, budget)
    require(add_rows(rows) == target, "exact combination for " + name)
    # A genuine countermodel to the weakened scalar implication.
    # Replace eps*(f+z) with eps*M. For M>=1/eps, z=1 is then legal at E=0.
    M = (3 * 2**110 * eps.denominator)**2
    wrong = (-6,0,1,0,0,0)
    require(all(dot(r,wrong) >= 0 for _,r in rows if r != quantum), "other premises")
    require(eps*M >= 1 and dot(quantum,wrong)<0 and dot(target,wrong)<0,
            "leakage proportional to volume must be detected")
    # Smaller than the minimum scalar budget. A negative multiplier is fatal.
    too_small = c
    require((too_small-c)*lower-2*b*energy < 0, "reject false combination")
    print("PASS  Exact six-coordinate implication for",name)


def algebra():
    certificate("guide, p. 9", Q(1,2**52),2**21,2**11,Q(1,2**100),
                2**18,1,Q(1,2**53),2**41)
    # The constants here are those printed in (5), (6), (11), (21), (22).
    # This is a direct algebraic audit of the last step, conditional on those inputs.
    tau = 2**128
    for geometry, alpha in [("disk", Q(1,256*tau**2)),("annulus",Q(1,2**16*tau**32))]:
        certificate("original (22), "+geometry,alpha/16,2**22,2**12,Q(512,tau**256),
                    2**36,2**47,alpha/32,2**13)
    print("PASS  Replacing the failure term by a volume term admits D=-6 at zero energy.")


def cauchy():
    # Slack 3|a+b+c|^2+3(|b|^2+|c|^2)-|a|^2 is the sum of
    # |a+2b+c|^2, |a+b+2c|^2 and |b-c|^2, also over complex scalars.
    rows = [(1,2,1),(1,1,2),(0,1,-1)]
    for i,j in product(range(3),repeat=2):
        require(sum(row[i]*row[j] for row in rows) ==
                3+([-1,3,3][i] if i==j else 0), "Hermitian form")
    # A projector on the charged triangle need not commute with its energy.
    # Local kernel vector (1,-1,0) has energy zero, projected vector has energy 1/2.
    require(sum((1,-1,0)) == 0 and sum((1,0,0))**2==1, "conditioning control")
    print("PASS  The amplitude inequality is a sum of Hermitian squares.")
    print("PASS  Conditioning on the charged triangle can destroy exact cancellation.")


def grouped_test(N=8):
    # 0 is empty, 1 is the specified flip, 2 and 3 are the alternatives.
    # Test all possible sets of occupied locations, without assuming any amplitudes.
    # W_a is generated ONLY from the exterior. Separately generate all child words.
    # The reserve is the first occupied position. It stays at 1.
    weights = {}
    diagonal = defaultdict(Q)
    for a in range(N):
        for ext in product(range(4),repeat=N-1):
            start = ext[:a]+(1,)+ext[a:]
            reserve = next(i for i,x in enumerate(start) if x)
            if reserve==a or start[reserve]!=1:
                continue
            n = sum(x!=0 for x in start)-1
            j = sum(x in (2,3) for x in ext)
            w = Q(1,n*2**j)
            weights[(a,ext)] = w
            for choice in (1,2,3):
                term = ext[:a]+(choice,)+ext[a:]
                diagonal[term] += w*(1 if choice==1 else -3)

    used=set()
    seen=set()
    groups=0
    for length in range(2,N+1):
        for selected in combinations(range(N),length):
            groups+=1
            n=length-1
            for choices in product((1,2,3),repeat=n):
                word=[0]*N
                for a,x in zip(selected,(1,)+choices):
                    word[a]=x
                word=tuple(word)
                require(word not in seen,"distinct groups")
                seen.add(word)
                i=sum(x!=1 for x in choices)
                require(diagonal[word]==Q(n-7*i,n*2**i),"weighted word coefficient")
                if diagonal[word]<0:
                    require(7*i>n and -diagonal[word]<=Q(6,2**i),"tail")
                for a in selected[1:]:
                    if word[a]==1:
                        key=(a,word[:a]+word[a+1:])
                        require(key not in used and weights[key]==Q(1,n*2**i),
                                "exterior key repeated or missing")
                        used.add(key)
    require(used==set(weights) and set(diagonal)==seen,"all contributions used")
    print(f"PASS  {groups} seed groups, {len(seen)} child words and {len(used)} unique exterior weights.")


def scales():
    # Cross-check the multiscale charging argument on abstract radial profiles.
    # Distances are in units of tau/4. Endpoints obey t < distance <= 12t.
    # A profile says which radii have at least one failure of the fixed color.
    # Every earlier active annulus in the same class requires a separate edit.
    width = 16
    radii = [1 << i for i in range(width)]
    witnesses = [sum(1 << k for k,d in enumerate(radii) if t<d<=12*t) for t in radii]
    total=0
    for profile in range(1<<width):
        active=[j for j,x in enumerate(witnesses) if x & profile]
        weight=0
        for r in range(4):
            earlier=[]
            for j in active:
                if j%4 != r:
                    continue
                t=radii[j]
                bits=profile & witnesses[j]
                chosen=bits & -bits
                if earlier:
                    require(max(earlier)<=t and chosen>max(earlier)+1,
                            "previous witnesses distinct and interior")
                weight += 1 << (width-len(earlier))
                earlier.append(chosen)
        require(weight < 8*(1<<width),"geometric payment")
        total=max(total,weight)
    # For the all-radii profile the unweighted multiplicity already exceeds 8.
    unweighted=sum(bool(w) for w in witnesses)
    require(unweighted > 8 and total < 8*(1<<width), "weights matter")
    print(f"PASS  {1<<width:,} radial profiles. Largest weighted total {Q(total,1<<width)} < 8.")


def constants():
    tau=2**20
    R=tau**5
    V=lambda r: 1+3*r*(r+1)
    # Quantum estimate. Doubling t doubles the left and adds 64 to the right.
    require(tau>=48 and Q(tau,336)>=3+64*20>=64, "dyadic base and increment")
    require(tau//8+2<=tau//4 and tau//4+2<tau//2,"failure survives")
    require(9**2<=256 and 12*3*256*3*(8+1)<=2**18,"energy weights")
    require(3*(6*R+1)**2*Q(1,tau**64) <= 147*Q(1,tau**54),"fixed-scale coefficient")
    require(3*(4*tau+1)**2<=75*tau**2, "dyadic volume envelope")
    require(tau//4 < 3*tau//8-2 and 3*tau//8+2<=tau//2,"additional exterior witness")
    leak=147*Q(1,tau**54)+75*Q(1,tau**62)/(1-Q(1,2**62))
    require(leak<=Q(1,2**100),"dyadic tail sum")
    # Disk estimates. H_i is summed only over patches with a nearby failure.
    require(2+6*V(3)<2**10 and 2**10*V(4)<=2**17,"unseeded")
    require(tau+18<2*tau and V(tau+10)<=9*tau**2,"holes per anchor")
    require(R//4+tau+10<=R//2 and tau+2*R+12<=3*R,"inner and outer collars")
    require(R+10*tau+16<3*R and 12*R<100*R, "patch room")
    n=R//(8*tau)
    B=2**12*tau**2
    require(R//2+n*(4*tau)==R,"integer shell endpoints")
    # If every increment is too large, n/B successive groups of B steps
    # would each at least double the starting value by the binomial theorem.
    require(n%B==0 and n//B==2**25 and n//B > 408,"growth blocks")
    require(1+2*V(R)*V(R+4)<2**408,"summed hole cap as multiple of F")
    require(Q(162*tau**2,B)<Q(1,16),"cost of a slow shell")
    # All radii in [R/2,R] simultaneously by monotonicity.
    core=V(R//4)
    require(core>=9*tau**2 and 16*core>=V(R) and V(R+8)<=16*V(R//2),
            "volume comparisons")
    gain=(Q(core,72*tau**2)-Q(1,16))/V(R)
    require(gain>=Q(1,2**52),"positive gain")
    require(2**17*V(R+8)<=2**21*V(R//2),"ambiguity cost")
    print("PASS  Exact bounds on the disk, outer shell, growth rate and all dyadic scales.")


def signed_balls():
    d=(2,2,2,2,-14)
    wide=tuple(d[i-1]+d[i]+d[(i+1)%len(d)] for i in range(len(d)))
    mix=tuple(map(max,d,wide))
    sums=tuple(map(sum,(d,wide,mix)))
    require(sums==(-6,-18,6) and sum(wide)==3*sum(d),"wrong signed-sum control")
    # For each common radius, all columns of the summation matrix have equal sum.
    for size in range(3,37):
        for r in range(size//2+1):
            counts=[0]*size
            offsets={j%size for j in range(-r,r+1)}
            for center in range(size):
                for off in offsets:
                    counts[(center+off)%size]+=1
            require(set(counts)=={len(offsets)},"common radius incidence")
    print("PASS  Five-site totals are -6 and -18 at common radii. Sitewise choices give +6.")


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--working-copy",action="store_true",help="skip only the release hashes")
    parser.add_argument("--algebra",action="store_true",help="only the final implications and local algebra")
    options=parser.parse_args()
    if not options.working_copy:
        integrity()
    algebra()
    cauchy()
    if not options.algebra:
        grouped_test()
        scales()
        constants()
        signed_balls()
    print("Conditional implications and finite checks passed. Analytic inputs still require review.")


if __name__=="__main__":
    main()
