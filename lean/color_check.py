#!/usr/bin/env python3
"""Independent integer checks for signed deficits. No Lean or third-party imports.
Uses explicit spin endpoints, oriented face labels and shortest path searches.
"""
from collections import Counter, deque
from itertools import product
from hnf_check import periods, require


class Torus:
    def __init__(self, a, b, c):
        # Columns (a,0),(c,b). Derive neighbors from the physical edges.
        if a <= 0 or b <= 0 or a % 3 or (c-b) % 3:
            raise ValueError("incompatible periods")
        self.basis = a, b, c
        self.q = a*b//3

        def index(i, j):
            n, y = divmod(j, b)
            return ((i-n*c) % a)*b+y

        self.pt = index
        self.X = range(a*b)
        self.hue = [(i-j) % 3 for i, j in product(range(a), range(b))]
        require(Counter(self.hue) == {k: self.q for k in range(3)}, self.basis)
        self.ends = []
        self.faces = []
        self.star = [set() for x in self.X]
        self.near = [set() for x in self.X]
        self.around = [set() for x in self.X]
        # Spin labels 3*x+direction. Face labels 2*x+orientation.
        for i, j in product(range(a), range(b)):
            x = index(i, j)
            y, z, t = index(i+1, j), index(i, j+1), index(i+1, j+1)
            self.ends.extend(((x, y), (z, x), (y, z)))
            self.faces.extend(((x, y, z), (t, y, z)))
        for e, (x, y) in enumerate(self.ends):
            self.near[x].add(y)
            self.near[y].add(x)
            self.star[x].add(e)
            self.star[y].add(e)
            require(self.hue[x] != self.hue[y], e)
        for f, tri in enumerate(self.faces):
            require({self.hue[x] for x in tri} == {0, 1, 2}, f)
            for x in tri:
                self.around[x].add(f)
        require(all(len(s) == 6 for s in self.star+self.around), self.basis)
        self.all = set(range(9*self.q))
        self.crystal = {3*x for x in self.X if self.hue[x] == 0}
        # A nonzero period of length <=4 would identify two points in B_2.
        d = self.dist([0])
        for r in range(5):
            lift = [(i, j) for i, j in product(range(-r, r+1), repeat=2)
                    if abs(i+j) <= r]
            require(len(lift) == 1+3*r*(r+1), r)
            require({x for x in self.X if d[x] <= r} == {index(i, j) for i, j in lift},
                    self.basis, r)
        self.wide = sum(t <= 2 for t in d) == 19

    def dist(self, sources):
        # None denotes an empty failure set, hence infinite passing distance.
        d = [None]*len(self.X)
        todo = deque(sources)
        for x in todo:
            d[x] = 0
        while todo:
            x = todo.popleft()
            for y in self.near[x]:
                if d[y] is None:
                    d[y] = d[x]+1
                    todo.append(y)
        return d

    def measure(self, w, tau=4):
        require(w <= self.all, "invalid occupation")
        bad = [set() for _ in range(3)]
        h = self.hue
        for x in self.X:
            if len(w & self.star[x]) != 1:
                bad[h[x]].add(x)
        for e in w:
            i, j = self.ends[e]
            bad[3-h[i]-h[j]].add(e//3)
        # Stable sort in original color order, best first.
        ds = [self.dist(s) if s else [float("inf")]*len(self.X) for s in bad]
        chosen = [max(range(3), key=lambda k: ds[k][x]) for x in self.X]
        best = [ds[chosen[x]][x] for x in self.X]
        fail = {x for x in self.X if best[x] <= tau}
        switch = {x for x in self.X if x not in fail and any(
            y not in fail and chosen[x] != chosen[y] for y in self.near[x])}
        for x in switch:
            require(best[x] <= len(self.X), "globally passing switch")
            t = tau
            while 2*t < best[x]:
                t *= 2
            require(sum(d[x] > t//2 for d in ds) >= 2, "dyadic ambiguity", x)
        # Count each face by its three corners. Also count by direct pushes.
        counts = Counter()
        pushes = Counter()
        for e in w:
            i, j = self.ends[e]
            target = j if h[j] == chosen[e//3] else i
            counts[target] += 1
            pushes.update(self.around[target])
        load = [sum(counts[x] for x in face) for face in self.faces]
        require(all(pushes[f] == val <= 18 for f, val in enumerate(load)), self.basis)
        signed = [2-load[2*x]-load[2*x+1] for x in self.X]
        require(sum(signed) == 6*(self.q-len(w)), self.basis, "signed total")
        de = self.dist(fail | switch)
        require(all(-34 <= val <= 2 and (not val or de[x] in (0, 1, 2))
                    for x, val in enumerate(signed)), self.basis, "support")
        require(sum(map(abs, signed)) <= 646*len(fail | switch), self.basis)
        require(bool(fail | switch) == all(bad), "global criterion")
        if w == self.crystal:
            require(not bad[0] and not bad[1] and set(chosen) == {0},
                    "global tie went to wrong color")
        return bad, fail, switch, signed


def main():
    try:
        Torus(6, 3, 1)
    except ValueError:
        pass
    else:
        raise AssertionError("invalid period accepted")
    tiny = Torus(3, 1, 1)
    for mask in range(512):
        tiny.measure({e for e in tiny.all if mask >> e & 1})
    print("All 512 words on the 9-spin quotient passed. Incompatible period rejected.")
    wide = labels = total = 0
    for a, b, c in periods():
        t = Torus(a, b, c)
        labels += 1
        wide += t.wide
        mixed = {e for e in t.all if (17*e*e+19*e+7*c+a+b) % 71 in range(12)}
        for w in (set(), t.all, t.crystal, t.crystal | {1}, t.crystal - {0}, mixed):
            t.measure(w)
            total += 1
    require((labels, wide) == (458, 296), labels, wide)
    print(f"{labels} period labels, {wide} with s >= 5. {total} signed totals and support checks.")
    # The overpacked path passes some color at every radius-four ball.
    # A test that omitted switches would give a false support estimate.
    for m, side in [(16, 69), (32, 132)]:
        t = Torus(side, side, 0)
        A = [t.pt(-i, -i) for i in range(m+1)]
        B = [t.pt(1-i, -i) for i in range(m+1)]
        path = (t.crystal - {3*x for x in A[1:m]}) | {3*x+1 for x in B[1:]}
        bad, fail, switch, signed = t.measure(path)
        require(bad[0] == {A[0]} and bad[1] == {B[m]}, "wrong ends")
        require(t.dist([A[0]])[B[m]] == 2*m-1, "unexpected wrap")
        require(len(path) == t.q+1 and sum(signed) == -6 and not fail and switch,
                "path control failed")
        print(f"N={9*t.q}, k={len(path)}, F_4=0, switches={len(switch)}, "
              f"sum d={sum(signed)}, sum |d|={sum(map(abs, signed))}.")
    print("PASS  Signed deficits, local support, dyadic switches and path controls.")


if __name__ == "__main__":
    main()
