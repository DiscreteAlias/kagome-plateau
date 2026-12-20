from math import gcd

def periods(a, b, c):
    M = a*b
    for j in range(a+1):
        y = j*b
        for x in range(-M+(M+j*c)%a, M-y+1, a):
            if (y or x > 0) and gcd((x-j*c)//a, j) == 1:
                yield max(abs(x), y, abs(x+y)), x*y*(x+y) == 0

def diameter(a, b, c):
    def cell(x, y):
        return (x-(y//b)*c)%a, y%b
    steps = [(1,0), (0,1), (1,-1), (-1,0), (0,-1), (-1,1)]
    ball = {(0,0)}
    for radius in range(a*b):
        if len(ball) == a*b:
            return radius
        ball |= {cell(x+i,y+j) for x,y in ball for i,j in steps}
    raise ArithmeticError("disconnected")

def check(q, a, b, c):
    M = 3*q
    lines = sorted(periods(a,b,c))
    s, t = lines[0][0], lines[1][0]
    if s < 5 or 3*(s+t) <= 2*q:
        return
    for r in range(1, min(q+1,s+t)+1):
        n = q+1-r
        caps = [L if n == 0 or (axis and 2*n*L <= M) else L-2
                for L,axis in lines if L < r+2]
        if sum(max(0,r-u) for u in caps) > r:
            continue
        if n < 2 or any(u == lines[i][0] for i,u in enumerate(caps)):
            raise ArithmeticError(("exception",q,a,b,c,r))
        for d in range(min(n-2,(r-1)//2)+1):
            ell = n-d
            m = q-ell
            if q*r > m*(s+t):
                continue
            def passes(B, strict):
                loss = 0
                for L,axis in lines:
                    cost = 3*m*L - max(B*L, int(strict and not axis))
                    loss += r-min(r,L-2,cost//M)
                    if loss > r:
                        return False
                return True
            if not passes(0,False):
                continue
            D = diameter(a,b,c)
            if D <= 2:
                raise ArithmeticError("diameter")
            h = 1+(d+D-3)//(D-2)
            B = max(0,h-ell//3)
            if h <= ell and passes(B,True):
                raise ArithmeticError(("survivor",q,a,b,c,r,d))

for q in range(7,128):
    for b in range(1,q+1):
        if q%b == 0:
            a = 3*(q//b)
            for c in range(b%3,a,3):
                check(q,a,b,c)
print("No survivors")
