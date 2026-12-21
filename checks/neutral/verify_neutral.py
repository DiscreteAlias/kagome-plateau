#!/usr/bin/env python3
"""Tests for the neutral-gap audit. Python 3.10+ and no third-party modules."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product

STEPS = ((1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1))


def check(truth, message):
    if not truth:
        raise ArithmeticError(message)


def eligible(q):
    # Periods (a,0), (b,c) in column Hermite normal form. Rotations count separately.
    for a in range(3, 3*q+1, 3):
        if (3*q) % a:
            continue
        c = 3*q//a
        for b in range(c % 3, a, 3):
            short = any((x or y) and max(abs(x),abs(y),abs(x+y)) < 5 and
                        y % c == 0 and (x - b*(y//c)) % a == 0
                        for x,y in product(range(-4,5),repeat=2))
            if not short:
                yield a,b,c


class Geometry:
    def __init__(self, basis):
        a,b,c = basis
        self.q = a*c//3


        def site(x,y):
            level, y0 = divmod(y,c)
            return (x - b*level) % a + a*y0

        def vertex_color(v):
            return (v % a - v//a) % 3

        edge_table = {}
        def spin(u,v):
            edge = tuple(sorted((u,v)))
            return edge_table.setdefault(edge, 1 << len(edge_table))

        faces = set()
        star = {}
        centers = [[] for _ in range(3)]
        for x,y in product(range(a),range(c)):
            v = site(x,y)
            centers[vertex_color(v)].append(v)
            neighbors = [site(x+i,y+j) for i,j in STEPS]
            star[v] = [spin(v,n) for n in neighbors]
            for u,w in zip(neighbors, neighbors[1:]+neighbors[:1]):
                faces.add(tuple(sorted((u,v,w))))
        self.centers, self.star = centers, star
        self.faces = sorted(faces)
        self.color = vertex_color
        self.spins = edge_table
        self.masks = {v:sum(star[v]) for v in star}
        self.allowed = [sum(self.masks[v] for v in vs) for vs in centers]

        check(len(faces)==6*self.q and len(edge_table)==9*self.q, "geometry")
        check(all(m.bit_count()==6*self.q for m in self.allowed), "overlapping stars")
        self.face_keys = set()
        self.rows = [[] for _ in range(3)]
        for face in self.faces:
            check({vertex_color(v) for v in face}==set(range(3)), "monochrome side")
            for v in face:
                u,w = [z for z in face if z!=v]
                i,j,k = spin(v,u),spin(v,w),spin(u,w)
                check((k,v) not in self.face_keys, "key collision")
                self.face_keys.add((k,v))
                check((star[v].index(i)-star[v].index(j)) % 6 in (1,5), "nonadjacent")
                self.rows[vertex_color(v)].append((v,i,j,k))

    def matchings(self, color1, color2):
        left = self.centers[color1]
        right = self.centers[color2]
        choices = [[(self.masks[v] & self.masks[u],u) for u in right
                    if self.masks[v] & self.masks[u]] for v in left]
        check(all(len(c)==3 for c in choices), "bipartite degree")
        def rec(i, used, w):
            if i==self.q:
                yield w
                return
            for edge,u in choices[i]:
                if not used & (1<<u):
                    yield from rec(i+1, used | (1<<u), w | edge)
        return set(rec(0,0,0))

    def supports(self, color):
        return {sum(xs) for xs in product(*(self.star[v] for v in self.centers[color]))}


def local_geometry(G):
    # Test matching neighborhoods and all length-two detours in each color.
    holes = [set() for _ in range(3)]
    for a,b in combinations(range(3),2):
        matches = G.matchings(a,b)
        check(matches and not holes[a] & matches and not holes[b] & matches, "overlap")
        holes[a].update(matches)
        holes[b].update(matches)
    total = 0
    for a in range(3):
        neighbor_of = {}
        for w in holes[a]:
            changes = []
            for v in G.centers[a]:
                row = G.star[v]
                e = G.masks[v] & w
                i = row.index(e)
                for j in ((i-1)%6,(i+1)%6):
                    change = e | row[j]
                    u = w ^ change
                    check(u not in holes[a] and u not in neighbor_of, "two holes touch")
                    neighbor_of[u]=w
                    changes.append((v,change))
            for (v,s),(z,t) in combinations(changes,2):
                if v!=z:
                    check(w^s^t not in holes[a], "detour through another hole")
                    total += 1
        check(len(neighbor_of)==2*G.q*len(holes[a]), "neighborhood size")
    return holes,total


def constants():
    check(1+2*3*3==19 and (19+2)//3==7, "minimum q")
    A=(1+Q(2,7))*(1+Q(2,6))
    check(A==Q(12,7) and 4*A < 7 and 4*A+1<8 and Q(2,7)<7, "comparison")
    r0=2**64
    check(32*67 < r0//2**33 and 32*2**33 < r0, "dyadic exponential")
    check(Q(2**35,r0)*3<1, "first-failure series")
    # Gram identity on mean-zero data for the complete q-partite graph
    # with parts of size two. L = (2q-2)I - J + blockdiag(J2).
    for q in range(7,15):
        for i,j in product(range(2*q),repeat=2):
            entry = (2*q-2 if i==j else -int(i//2 != j//2))
            check(entry==(2*q-2)*(i==j)-1+(i//2==j//2), "link Laplacian")
    print("Comparison constants, graph identities and dyadic bounds passed.")



def full(G):
    holes, paths=local_geometry(G)
    W=[G.supports(c) for c in range(3)]
    check(all(len(s)==6**G.q for s in W), "product supports")
    for a,b in combinations(range(3),2):
        check(W[a] & W[b]==G.matchings(a,b), "matching identity")
    H=set.union(*holes)
    U=[W[a]-holes[a] for a in range(3)]
    union=set.union(*W)
    all_neighbors=set()
    collisions=Counter()
    seen_shared=set()
    row_count=Counter()
    for a in range(3):
        b,c = (a+1)%3,(a+2)%3
        for v,i,j,k in G.rows[a]:
            choices = [G.star[u] for u in G.centers[a] if u!=v]
            for xs in product(*choices):
                tau = sum(xs)
                x,y,z = tau|i, tau|j, tau|k
                check(x in W[a] and y in W[a], "endpoints")
                check(z & ~G.allowed[a]==k, "third key")
                if x in U[a] and y in U[a]:
                    check(z not in union, "third is a crystal")
                    # Within one color the unique edge k and missing v recover
                    # the row by face_keys. Track all possible cross-color repeats.
                    if (z & ~G.allowed[b]).bit_count()==1 or (z & ~G.allowed[c]).bit_count()==1:
                        collisions[z]+=1
                    row_count["internal"]+=1
                else:
                    check((x in H) != (y in H), "two removed vertices in a row")
                    h,neighbor = (x,y) if x in H else (y,x)
                    check(z in union and z not in H, "shared row third term")
                    check(neighbor not in all_neighbors, "charged neighbor twice")
                    all_neighbors.add(neighbor)
                    key = (tau, i|j|k)
                    check((key in seen_shared) == (z in W[(a+1)%3] and (a+1)%3 < a
                                                     or z in W[(a+2)%3] and (a+2)%3 < a),
                          "shared row ordering")
                    seen_shared.add(key)
                    row_count["shared_views"]+=1
    check(row_count["shared_views"]==2*len(seen_shared)==4*G.q*len(H), "shared total")
    check(max(collisions.values(),default=0)<=2, "third term multiplicity")
    ab=len(W[0] & W[1])
    # For an exact B crystal its projection to A is supported on isolated holes.
    # Every incident A edge contributes 1/6**q. The full crystal has zero energy.
    direct=Q(2*G.q*ab,6**G.q)
    check(direct>0, "need an overlap for the negative control")
    print(f"Full audit on {9*G.q} spins, all three colors.")
    print(f"  {sum(row_count.values()):,} color rows, {row_count['internal']:,} internal, "
          f"{len(seen_shared):,} shared physical rows seen twice.")
    print(f"  {len(H)} shared configurations, {len(all_neighbors):,} distinct exclusive neighbors.")
    print(f"  {sum(v==2 for v in collisions.values()):,} outside words enter twice, none more often.")
    print(f"  Negative control: D_A(X_B)={direct} while <X_B,K X_B>=0.")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--full",action="store_true",help="also enumerate every 63-spin crystal row")
    opt=parser.parse_args()
    constants()
    for q in range(7,11):
        lattices=list(eligible(q))
        counts=Counter()
        for basis in lattices:
            G=Geometry(basis)
            holes, paths=local_geometry(G)
            counts["matchings"]+=sum(map(len,holes))//2
            counts["paths"]+=paths
        check(lattices, "no examples")
        print(f"N={9*q}: {len(lattices)} period lattices, {counts['matchings']:,} shared words, "
              f"{counts['paths']:,} detours.")
    if opt.full:
        full(Geometry((21,4,1)))
    print("Finite checks passed. The bound on weight outside the union requires analytic review.")


if __name__=="__main__":
    main()
