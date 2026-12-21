#!/usr/bin/env python3
"""Exact checks for the discrete kagome bound. Python >=3.10, standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def require(test, explanation):
    if not test:
        raise ArithmeticError(explanation)


def triangle():
    # Right minus left of the amplitude comparison as a sum of three squares.
    # Check both Hermitian forms by comparing their real symmetric Gram matrices.
    rows = [(1, 2, 1), (1, 1, 2), (0, 1, -1)]
    for i, j in product(range(3), repeat=2):
        want = 3 + ([-1, 3, 3][i] if i == j else 0)
        require(sum(v[i] * v[j] for v in rows) == want, "triangle form")

    # Enumerate all words with 0 or 1 flip per up triangle on a tiny block.
    # 0 denotes empty, 1 denotes the specified edge, 2 and 3 the other edges.
    # Seeds may also contain empty triangles. Use an arbitrary proper subset.
    n, m = 7, 4
    seeds = {w for w in product(range(2), repeat=n)
             if sum(w) >= m and (w[0] or w[2])}
    layers = [seeds]
    links = []
    for i in range(m):
        parents, next_words = Counter(), set()
        exterior = set()
        for w in layers[i]:
            require(w.count(1) >= m-i, "insufficient choices")
            for a, value in enumerate(w):
                if value != 1:
                    continue
                key = (a, w[:a], w[a+1:])
                require(key not in exterior, "exterior collision")
                exterior.add(key)
                for replacement in (2, 3):
                    v = w[:a] + (replacement,) + w[a+1:]
                    next_words.add(v)
                    parents[v] += 1
        require(max(parents.values()) <= i+1, "predecessor count")
        layers.append(next_words)
        links.append(exterior)
    outside = set.union(*links)
    require(sum(map(len, links)) == len(outside), "ambiguous exterior projection")

    for mode in (0, 1, 2):
        def amp(w):
            if mode == 0:
                return (-2)**w.count(1)  # all triangle sums vanish
            if mode == 1:
                return int(w in seeds)
            return (sum((j+1)*d**2 for j, d in enumerate(w)) % 19) - 9

        twice_energy = sum(sum(amp(u+(j,)+v) for j in (1, 2, 3))**2
                           for _, u, v in outside)
        if mode == 0:
            require(twice_energy == 0, "local kernel test")
        mass = [sum(amp(w)**2 for w in layer) for layer in layers]
        for i in range(m):
            require((m-i)*mass[i] <= 3*twice_energy + 3*(i+1)*mass[i+1],
                    "layer inequality")
    print(f"Triangle Gram identity and {len(outside)} exterior restrictions passed.")


def scales():
    # Test the multiplicity argument with an interior allowance of two.
    # Distances are scaled by four. At t the interior is [0,t] and
    # the witness interval is (t,12t]. Exhaust all subsets of 16 distances.
    ts = [1 << j for j in range(16)]
    inside = [sum(1 << j for j,d in enumerate(ts) if d <= t) for t in ts]
    annuli = [sum(1 << j for j,d in enumerate(ts) if t < d <= 12*t) for t in ts]
    cap, max_active = 2, 0
    for mask in range(1 << len(ts)):
        active = sum(1 for ball, shell in zip(inside, annuli)
                     if (mask & ball).bit_count() <= cap and mask & shell)
        max_active = max(max_active, active)
    require(max_active <= 4*(cap+1), "scale multiplicity")
    # Sharpness on general radii: one witness can serve four consecutive scales.
    worst = [12 * 16**j for j in range(cap+1)]
    active = sum(1 for t in ts if sum(d <= t for d in worst) <= cap
                 and any(t < d <= 12*t for d in worst))
    require(active == 4*(cap+1), "four classes are needed in this counting argument")
    print(f"65,536 radial patterns passed. Extremal example attains {active} scales at cap {cap}.")


def arithmetic():
    r, edits = 1 << 128, 1024
    P, C = r**32, r**256
    L = (1 << 40) * C**2
    # g is represented only by 0 < g <= 1. No giant-matrix eigenvalues are evaluated.
    require(L == 1 << 65576 and L >= 1 << 47, "bound on L")
    require(r >= 48*edits and 6*edits*24 <= 2**18 and r >= 2**72, "edit recursion")
    require(3*edits == 4*768 and Q(2**18, r) < Q(1, 2), "geometric sum")
    energy_cost = 3*24*3*256*(4*(25*edits+1)+1)
    require(9**2 <= 256 and energy_cost < 2**36, "operator multiplicity")
    eps = Q(2**9, r**256)
    # (4t+1)^2 <= 25t^2 and each dyadic step multiplies t^-766 by 2^-766.
    residual = 3*Q((6*C+1)**2, r**768) + 75*Q(1, r**766)/(1-Q(1, 2**766))
    require(residual <= eps < Q(1, 2), "probability tail")
    Delta, w = r**5, 2*r
    require(2+6*7**2 <= 2**10 and 2**10*9**2 <= 2**17, "local support")
    require(18*(2*r+21)**2*8 < 2**12*r**2, "boundary absorption")
    layers = (Delta-w)//(2*w)
    require(layers >= r**4//8 and layers//(2**12*r**2)>65541, "hole growth")
    require(2*(2*C+1)**2 < 2**65541, "maximum number of holes")
    smax = 100*P
    require(3*smax*1000*C < L, "finite remainder")
    for disk in (True, False):
        R = P if disk else C
        T = 1 << (256 if disk else 2048)
        require(T**16 == R and T>=r and R-Delta>R//2, "collar")
        if disk:
            def vol(u):
                return 1+3*u*(u+1)
            small, low, upper, full = vol(R//2), vol(R-Delta), vol(R+8), vol(R)
            require(3*(6*R+1)**2 < L, "disk size")
            delta, alpha = Q(4*Delta,R), Q(1,256*r*r)
        else:
            # Divide the annular volume bounds by s. The worst losses have s=smax.
            small, low = R-2*smax+1, 2*(R-Delta-smax)+1
            upper, full = 2*(R+8+smax)+1, 2*(R+smax)+1
            delta, alpha = Q(2*Delta+4*smax,R), Q(1,65536*P)
            J0 = R+100*(T+smax+1)
            require(2*(J0+smax+100)<1000*C and 8*smax*J0 < L, "annulus size")
            loss = 21*smax+4*smax*(100*(T+smax+1)+smax)
            require(loss <= R//4 and 4*smax*alpha <= Q(1,4), "annular gain")
        require(8*small>=full and upper<=8*low, "volume comparisons")
        require(Q(full-low, full) <= delta, "loss estimate")
        require(2**17*delta <= alpha/16, "coverage absorption")
        require(alpha <= Q(1,72*r*r) and 2**23*eps <= alpha/32, "final absorption")
    require(8*2**17 + 2**17 <= 2**22 and 8*18 <= 2**22, "switch cost")
    require(2**59+2**12*L <= 2**13*L, "total energy coefficient")
    print("Exact constants passed for both geometries, including the final absorption.")


def path_word(m):
    # Section 2.1. Keep test radius 4 fixed, then separate the two endpoints.
    r = 4
    side = 6*m
    sites = list(product(range(side), repeat=2))

    def move(x, i, j):
        return (x[0]+i) % side, (x[1]+j) % side

    def dist(x, y):
        i, j = move(x, -y[0], -y[1])
        return min(max(abs(u), abs(v), abs(u+v))
                   for u in (i, i-side) for v in (j, j-side))

    def color(x):
        return (x[0]-x[1]) % 3

    def A(i):
        return move((0,0), -i, -i)

    def B(i):
        return move(A(i), 1, 0)

    edges = {(p, move(p,1,0)) for p in sites if color(p) == 0}
    edges -= {(A(i), B(i)) for i in range(1,m)}
    edges |= {(A(i), B(i+1)) for i in range(m)}
    q = len(sites)//3
    require(len(edges) == q+1 and dist(A(0), B(m)) == 2*m-1, "path endpoints")
    degree = Counter(p for edge in edges for p in edge)
    require({p for p in sites if color(p)!=2 and degree[p]!=1} == {A(0),B(m)},
            "unexpected failures")
    # Every C site fails its own first test so b_C<=1.
    radii = {p: (dist(p,A(0)),dist(p,B(m))) for p in sites}
    labels = {p: int(a < b) for p,(a,b) in radii.items()}
    require(min(max(v) for v in radii.values())>r, "not locally invisible")
    steps = [(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)]
    switches = {p for p in sites if any(labels[p]!=labels[move(p,*v)] for v in steps)}
    require(switches, "no switch found")
    for p in switches:
        a, b = radii[p]
        t = 1 << (max(a,b).bit_length()-1)
        require(t >= r and min(a,b) > t//2 and max(a,b) <= 2*t, "switch cover")
    owner = Counter()
    for a, b in edges:
        require(color(a)==0 and color(b)==1, "type")
        anchor = a if b == move(a,1,0) else b
        require(anchor==a or a==move(b,0,1), "up-face anchor")
        owner[(a,b)[labels[anchor]]] += 1
    # Each triangular face contributes 1 minus its corner ownership sum.
    d = {}
    for p in sites:
        up = owner[p]+owner[move(p,1,0)]+owner[move(p,0,1)]
        down = owner[move(p,1,1)]+owner[move(p,1,0)]+owner[move(p,0,1)]
        if up+down != 2:
            d[p] = 2-up-down
    require(sum(d.values())==-6, "missing single-flip deficit")

    def offsets(a):
        return [(i,j) for i,j in product(range(-a,a+1), repeat=2)
                if max(abs(i),abs(j),abs(i+j))<=a]

    ball = offsets(4)
    require(all(any(move(p,*v) in switches for v in ball) for p in d),
            "deficit too far from switch")
    # Use the radius that maximizes the signed sum separately at every anchor.
    sums = []
    for radius in (3,4):
        c = Counter()
        for p, v in d.items():
            for i,j in offsets(radius):
                c[move(p,i,j)] += v
        sums.append(c)
    largest = sum(max(s[p] for s in sums) for p in sites)
    loss = (len(ball)-len(offsets(3)))*sum(map(abs,d.values()))
    require(-6*len(ball) >= largest-loss, "adaptive coverage")
    require(largest > -6*len(ball), "negative control did not distinguish varying radii")
    print(f"{3*len(sites):6} spins  k={q+1:5}  F_4=0  switches={len(switches):4}  "
          f"deficit={sum(d.values())}  variable-radius sum={largest:4}  fixed={-6*len(ball)}")


if __name__ == "__main__":
    triangle()
    scales()
    arithmetic()
    for m in (8, 16, 32, 64):
        path_word(m)
    print("Checks passed. These are finite tests, not verification of the full proof.")
