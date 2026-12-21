"""Period lattices via cyclic quotients. The Hermite labels are output data only."""
from itertools import product
from math import gcd, isqrt
from functools import lru_cache


def check(ok, info):
    if not ok:
        raise ArithmeticError(info)


def rho(x, y):
    return max(abs(x), abs(y), abs(x+y))


@lru_cache(None)
def projective(h):
    """One primitive linear functional modulo h per kernel, using prime powers."""
    m = h
    charts = []
    p = 2
    while m > 1:
        if m % p:
            p += 1
            continue
        f = 1
        while m % p == 0:
            m //= p
            f *= p
        unit = (h//f) * pow(h//f, -1, f)
        charts.append([(unit, t*unit) for t in range(f)] +
                      [(t*unit, unit) for t in range(0, f, p)])
    return tuple((sum(a for a,b in row)%h, sum(b for a,b in row)%h)
                 for row in product(*charts))


class Torus:
    """The periods are g times the kernel of u*x+v*y modulo h."""
    def __init__(self, g, h, u, v):
        self.g, self.h, self.u, self.v = g, h, u, v
        self.M = g*g*h
        self.q = self.M//3
        self.code = g,h,u,v
        check(self.M % 3 == 0 and gcd(u,v,h) == 1, self.code)

    def point(self, x, y):
        g = self.g
        return x%g, y%g, (self.u*(x//g) + self.v*(y//g)) % self.h

    def contains(self, x, y):
        return self.point(x,y) == (0,0,0)

    def label(self):
        # Only used for matching the paper's records. Find the first positive
        # horizontal period and the offset at the necessary vertical spacing.
        a = next(x for x in range(1,self.M+1) if self.contains(x,0))
        b = self.M//a
        c, = [x for x in range(a) if self.contains(x,b)]
        check(a*b == self.M and a%3 == (c-b)%3 == 0, self.code)
        return self.q,a,b,c

    def lines(self, limit=None):
        """Lift all residues in the kernel, then keep the shortest on each ray."""
        if limit is None:
            limit = self.M
        g,h = self.g,self.h
        B = limit//g
        rays = {}
        for j in range(h):
            x0, y0 = self.v*j % h, -self.u*j % h
            for x in range(x0, B+1, h):
                low = 1 if x == 0 else -B
                high = B-x
                for y in range(low+(y0-low)%h, high+1, h):
                    a = max(x,abs(y),x+y)
                    mult = gcd(x,y)
                    ray = x//mult,y//mult
                    if ray not in rays or rays[ray][0]>a*g:
                        rays[ray] = (a*g, x*y*(x+y)==0, g*x, g*y)
        return sorted(rays.values())

    def diameter(self):
        # Count distinct classes on planar hexagons in order of increasing radius.
        seen = {self.point(0,0)}
        for r in range(1,self.M+1):
            x,y = r,0
            for i,j in [(-1,1),(-1,0),(0,-1),(1,-1),(1,0),(0,1)]:
                for step in range(r):
                    seen.add(self.point(x,y))
                    x,y = x+i,y+j
            if len(seen)==self.M:
                return r
        raise ArithmeticError("incomplete quotient")


def tori(q):
    M = 3*q
    count = 0
    for g in range(1,isqrt(M)+1):
        if M%(g*g):
            continue
        h = M//(g*g)
        for u,v in projective(h):
            if g%3 and (h%3 or (u+v)%3):
                continue
            count += 1
            yield Torus(g,h,u,v)
    check(count == sum(t for t in range(1,q+1) if q%t==0), ("divisor sum",q,count))
