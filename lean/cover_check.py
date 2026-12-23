#!/usr/bin/env python3
"""Exact diagnostics on small charts. All load arithmetic is in quarters.
The theorem uses the full guide scales. The executable only tests local steps.
"""
from collections import Counter, defaultdict
from itertools import product
from color_check import Torus, require


def face_sides(host):
    def edge(x, y):
        pair = host.star[x] & host.star[y]
        require(len(pair) == 1, "chart needs unambiguous edges")
        return next(iter(pair))
    return [{edge(i, j), edge(j, k), edge(k, i)} for i, j, k in host.faces]


def walk_check():
    """Exhaust all nonbacktracking length-seven walks from one up face."""
    t = Torus(15, 15, 3)
    sides = face_sides(t)
    across = defaultdict(set)
    for f, edges in enumerate(sides):
        for e in edges:
            across[e].add(f)
    result = Counter()

    def visit(faces, steps):
        if len(steps) == 7:
            if len(set(faces)) == 8:
                result["open"] += 1
            else:
                loops = [(a, b) for a in range(8) for b in range(a+1, 8)
                         if faces[a] == faces[b]]
                require(all(b-a == 6 for a, b in loops), "short closure", steps)
                for a, b in loops:
                    require(any(t.star[x] == set(steps[a:b]) for x in t.ends[steps[3]]),
                            "non-star closure", steps)
                result["star"] += 1
            return
        f = faces[-1]
        for e in sorted(sides[f]):
            if steps and steps[-1] == e:
                continue
            dest, = across[e] - {f}
            visit(faces+[dest], steps+[e])

    visit([0], [])
    require(sum(result.values()) == 192 and min(result.values()) > 0, result)
    print(f"192 seven-crossing walks. {result['open']} have eight different faces, "
          f"{result['star']} close a star.")


def components(sides, chart, cut):
    """Read the actual dual paths and cycles of a vertex cut, including rim ends."""
    adj = defaultdict(list)
    for f in chart:
        edges = [e for e in sides[f] if e in cut]
        require(len(edges) in (0, 2), "odd face")
        if edges:
            a, b = edges
            adj[a].append((b, f))
            adj[b].append((a, f))
    require(all(1 <= len(v) <= 2 for v in adj.values()), "dual degree")
    used = set()
    for start in sorted(adj, key=lambda k: (len(adj[k]), k)):
        if start in used:
            continue
        nodes, faces = [], []
        e = start
        while e not in used:
            used.add(e)
            nodes.append(e)
            opts = [(d, f) for d, f in adj[e] if not faces or f != faces[-1]]
            if not opts:
                break
            e, f = min(opts)
            faces.append(f)
        loop = len(faces) == len(nodes)
        require(len(set(faces)) == len(faces), "face repeated")
        require(e == start if loop else len(adj[e]) == len(adj[start]) == 1, "bad end")
        yield nodes, faces, loop


def example(t, sides, mask, seed, stats):
    # Centered 36 x 36 chart. Send from radius 13. Every sender has margin 4.
    X = t.X
    dist = t.dist([0])
    chart = {2*t.pt(i, j)+b for i, j, b in product(range(-18, 18), range(-18, 18), range(2))}
    cut = {e for e, (y, z) in enumerate(t.ends) if mask[y] != mask[z]}
    paid = {}
    w = set()
    used_faces = set()
    qload = Counter()
    ring_hue = {}
    for nodes, faces, loop in components(sides, chart, cut):
        require(used_faces.isdisjoint(faces), "two routes on a face")
        used_faces.update(faces)
        k = (seed*37 + nodes[0]*11 + len(nodes)//2) % len(nodes) if loop else len(nodes)//2
        if seed == 12 and loop and len(faces) == 6:
            # Horizontal matching between colors 0 and 1, routed about 1.
            # Drop the mark at the origin to split the preferred colors.
            k, = [i for i, e0 in enumerate(nodes)
                  if e0 % 3 == 0 and t.hue[e0//3] == 0]
            if nodes[k] == 0:
                continue
        e = nodes[k]
        w.add(e)
        if dist[e//3] > 13:
            continue
        if loop and len(faces) == 6:
            center, = [y for y in t.ends[e] if t.star[y] == set(nodes)]
            require(t.around[center] == set(faces), "partial star")
            for f in faces:
                ring_hue[f] = t.hue[center]
            pay, rate = faces, 4
            stats["hex"] += 1
        else:
            if loop:
                require(len(faces) >= 8, "short nonstar")
                pay = [faces[j % len(faces)] for j in range(k-4, k+4)]
                stats["long"] += 1
            else:
                require(4 <= k <= len(faces)-4, "rim too close")
                pay = faces[k-4:k+4]
                stats["line"] += 1
            rate = 3
        require(len(set(pay))*rate == 24, "wrong total")
        paid[e] = {f: rate for f in pay}
        qload.update(paid[e])
    # Arbitrary exterior occupations are allowed, including nonmatching ones.
    exterior = t.all - set().union(*(sides[f] for f in chart))
    w.update(e for e in exterior if (e*7 + seed) % 5 == 0)
    require(set(qload.values()) <= {3, 4}, "overlap")
    bad, _, _, signed = t.measure(w)
    ds = [t.dist(s) if s else [10**6]*len(X) for s in bad]
    chosen = [max(range(3), key=lambda k: ds[k][x]) for x in X]
    best = [ds[chosen[x]][x] for x in X]
    global_faces = {}
    for e in w:
        a, b = t.ends[e]
        target = b if t.hue[b] == chosen[e//3] else a
        global_faces[e] = t.around[target]
    holes = {f for f in range(2*len(X)) if qload[f] < 4}
    dh = t.dist({f//2 for f in holes})
    for y in X:
        # A first failure at radius r must have a hole at distance <=r.
        require(dh[y] <= best[y], "hole witness", y)
        if dh[y] > 0:
            alpha = ring_hue[2*y]
            require(ring_hue[2*y+1] == alpha and ds[alpha][y] >= dh[y],
                    "wrong passing color", seed, y)
            stats["full"] += 1
        if best[y] <= 3 and dist[y] <= 5:
            stats["fail"] += 1
    for r, mid in product((1, 2, 3), (7, 8, 9)):
        lo, hi = mid-4-r-1, mid+2+r
        if lo < r:
            continue
        inner_fail = {y for y in X if best[y] <= r and dist[y] <= lo-r}
        inner_holes = {f for f in holes if dist[f//2] <= lo}
        require(len(inner_fail) <= (1+3*r*(r+1))*len(inner_holes), "coverage")
        shell = {f for f in holes if lo < dist[f//2] <= hi}
        d_shell = t.dist({f//2 for f in shell})
        shortfall = sum(4-qload[f] for f in chart if dist[f//2] <= mid)
        balance = 0
        for e in w:
            charge = 4*sum(dist[f//2] <= mid for f in global_faces[e]) - sum(
                v for f, v in paid.get(e, {}).items() if dist[f//2] <= mid)
            balance += charge
            if charge <= 0:
                continue
            y = e//3
            require(mid-4 < dist[y] <= mid+2 and charge <= 24, "escaped collar")
            if d_shell[y] is not None and d_shell[y] <= r:
                stats["hole"] += 1
            else:
                require(sum(z[y] > r for z in ds) >= 2, "missing ambiguity")
                require(best[y] <= 3*13, "no nearby failure")
                stats["pair"] += 1
        d = 4*sum(signed[y] for y in X if dist[y] <= mid)
        require(shortfall >= len(inner_holes) and d == shortfall-balance, "wrong sign")
        stats["checks"] += 1
        if balance:
            stats["nonzero"] += 1


def main():
    walk_check()
    stats = Counter()
    for c in (0, 9):
        t = Torus(48, 48, c)
        sides = face_sides(t)
        for seed in range(13):
            if seed == 0:
                mask = [False]*len(t.X)
            elif seed == 1:
                mask = [x//48 % 3 == 0 for x in t.X]
            elif seed == 2:
                mask = [x in {0, t.pt(1, 0)} for x in t.X]
            elif seed == 3:
                mask = [h == 0 for h in t.hue]
            elif seed == 12:
                mask = [h == 1 for h in t.hue]
            elif seed == 4:
                mask = [h == 0 and x != 0 for x, h in enumerate(t.hue)]
            elif seed == 5:
                mask = [(x//48 % 6, x % 48 % 6) in {(0, 0), (1, 0)} for x in t.X]
            else:
                mask = [(x*x*7+seed*x+3) % 113 < seed*4 for x in t.X]
            example(t, sides, mask, seed, stats)
    for key in ("hex", "line", "long", "full", "fail", "hole", "pair", "nonzero"):
        require(stats[key] > 0, "control not exercised", key)
    print(f"26 cut routings. Paid {stats['hex']} stars, {stats['long']} longer cycles "
          f"and {stats['line']} open paths.")
    print(f"{stats['checks']} small shell checks, {stats['nonzero']} with nonzero net charge.")
    print(f"Positive charges near a hole: {stats['hole']}. Requiring two colors: {stats['pair']}.")
    print("PASS  Local hole witnesses, coverage, load conservation and signed comparison.")


if __name__ == "__main__":
    main()
