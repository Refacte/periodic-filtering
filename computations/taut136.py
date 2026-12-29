"""Exact all-interval signed error budgets with arbitrary nonnegative increments.
Only the final radical evaluation is rounded. Run with Python -B and assertions enabled.
No stationary equations or unobserved physical coefficients are supplied.
"""
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import isqrt, prod
from random import Random
assert __debug__


def rat(q):
    return type(q) in (int, F)


def slope(x, y):
    return (y[1]-x[1]) / (y[0]-x[0])


def radical(q, scale):
    u = isqrt(q.numerator * scale**2 // q.denominator)
    return u, u + int(u*u*q.denominator != q.numerator*scale**2)


class Tube:
    """Nodes are (T,S or S+B,index). Lower fan ordinates may temporarily fall."""
    def __init__(self, bits):
        assert type(bits) == int and bits > 0
        self.scale = 2**bits
        start = (F(1), F(0), 0)
        self.L = deque([start])
        self.U = deque([start])
        self.path = [start]
        self.left = self.right = 0
        self.pushes = self.back = self.front = self.left_commits = 0

    def update(self, a, b, sign):
        # Same dyadic bounds removed componentwise when an old edge leaves.
        q = (b[1]-a[1])*(b[0]-a[0])
        assert b[0] > a[0] and q >= 0
        x, y = radical(q, self.scale)
        self.left += sign*x
        self.right += sign*y

    def step(self, T, S, B, i):
        U, L = self.U, self.L
        u, l = (T,S+B,i), (T,S,i)
        while len(U) > 1 and slope(U[-2], U[-1]) >= slope(U[-1], u):
            self.update(U[-2], U[-1], -1)
            U.pop()
            self.back += 1
        self.update(U[-1], u, 1)
        U.append(u)
        while len(L) > 1 and slope(L[-2], L[-1]) <= slope(L[-1], l):
            L.pop()
            self.back += 1
        L.append(l)
        self.pushes += 2
        assert U[0] == L[0] == self.path[-1]
        while slope(L[0], L[1]) > slope(U[0], U[1]):
            # The crossing side is a new single segment.
            if len(U) == 2:
                assert len(L) > 2
                self.update(U[0], U[1], -1)
                self.update(L[0], L[1], 1)
                L.popleft()
                U[0] = L[0]
                self.update(U[0], U[1], 1)
                self.left_commits += 1
            else:
                assert len(L) == 2
                # Old first upper segment is still paid in the committed path.
                U.popleft()
                L[0] = U[0]
            self.path.append(U[0])
            self.front += 1
        assert self.front+self.back <= self.pushes
        assert 0 <= self.left <= self.right
        return F(self.left, self.scale), F(self.right, self.scale)

    def witness(self):
        # Optional traceback once for a chosen end. Not part of the scan cost.
        return self.path + list(self.U)[1:]


def all_ends(z0, steps, B, bits=96, inspect=None):
    """steps=(cap,prediction,increment). Yield exact rational intervals."""
    assert rat(z0) and rat(B) and B >= 0
    p, s, z = F(1), F(0), F(z0)
    algo = Tube(bits)
    for i,(r,d,b) in enumerate(steps,1):
        assert type(r)==F and 0 < r < 1 and rat(b) and b>=0 and rat(d)
        p *= r
        s += b
        z = r*z+d
        lo, hi = algo.step(1/(p*p), s, F(B), i)
        if inspect:
            inspect(algo)
        yield z-p*hi,z-p*lo


def expanded(nodes, T):
    y = [F(0)]
    for x,v in zip(nodes,nodes[1:]):
        for i in range(x[2]+1,v[2]+1):
            y.append(x[1]+(T[i]-x[0])*slope(x,v))
    return y


def support(y, T, S, B):
    n = len(y)-1
    assert y[0] == 0 and y[-1] == S[n]+B
    if any(y[i] < S[i] or y[i] > S[i]+B or y[i-1]>y[i] for i in range(1,n+1)):
        return False
    h = [(y[i]-y[i-1])/(T[i]-T[i-1]) for i in range(1,n+1)]
    return all((l>=r or y[i]==S[i]+B) and (l<=r or y[i]==S[i])
               for i,(l,r) in enumerate(zip(h,h[1:]),1))


def exhaust(T, S, B, m):
    # Enumerate candidate contact sets independently of the scan.
    out = set()
    for v in product(range(3), repeat=m-1):
        a = [(T[0],F(0),0)]
        a += [(T[i], S[i]+(k-1)*B, i) for i,k in enumerate(v,1) if k]
        a.append((T[m],S[m]+B,m))
        y = expanded(a,T)
        if support(y,T,S,B):
            out.add(tuple(y))
    assert len(out)==1
    return list(out)[0]


def check(steps, B, exhaustive=False):
    T,S = [F(1)],[F(0)]
    for r,_,b in steps:
        T.append(T[-1]/(r*r))
        S.append(S[-1]+b)
    stats = []
    def audit(algo):
        v = algo.witness()
        m = v[-1][2]
        y = expanded(v,T)
        assert support(y,T,S,B)
        if exhaustive:
            assert tuple(y) == exhaust(T,S,B,m)
        assert all(y[i]-y[j] <= B+S[i]-S[j] for j in range(m) for i in range(j+1,m+1))
        pairs = [radical((b[1]-a[1])*(b[0]-a[0]),algo.scale) for a,b in zip(v,v[1:])]
        assert tuple(map(sum,zip(*pairs))) == (algo.left,algo.right)
        stats.append((m,algo.back,algo.left_commits,algo.front-algo.left_commits))
    list(all_ends(0,steps,B,inspect=audit))
    return stats[-1]


if __name__ == "__main__":
    from signedhull135 import affine
    rng=Random(136)
    short=long=lower=upper=0
    for run in range(120):
        n = 1+run%6 if run<48 else rng.randrange(5,29)
        B=F(rng.randrange(7),5)
        steps = [(F(rng.randrange(1,10),10), 0, F(rng.randrange(8),3)) for _ in range(n)]
        if run%5==0:
            steps=[(r,d,0) for r,d,b in steps]
        m,_,l,u=check(steps,B,run<48)
        if run<48: short+=m
        else:long+=m
        lower+=l
        upper+=u
    assert lower and upper
    print('PASS all contacts, further certified ends, lower and upper commits',short,long,lower,upper)
    total=0
    for rep in range(50):
        z0=F(rng.randrange(-7,7),2)
        B,a=F(rng.randrange(6),5),F(rng.randrange(7),3)
        steps=[(F(i,i+1),F(rng.randrange(-7,7),3)) for i in range(1,18)]
        v=[(r,d,a*a*(1-r)/(1+r)) for r,d in steps]
        for (l,h),(_,u,w) in zip(all_ends(z0,v,B), affine(z0,steps,a,B), strict=True):
            assert l<=u and (u-l)**2>=w
            assert h>=u or (u-h)**2<=w
            total+=1
    print('PASS comparisons with affine envelope',total)
    monitor=[]
    v=((F(i,i+1),0,F((i%8)**2 if i%2 else 0,3)) for i in range(1,4097))
    list(all_ends(0,v,F(1,4),inspect=lambda a: monitor.append(a)))
    z=monitor[-1]
    assert z.pushes==8192 and z.front+z.back<=8192
    print('PASS oscillating inflow pushes, back pops, commits',z.pushes,z.back,z.front)
    for j in [370,371]:
        caps=[F(i-21,i+3) for i in range(j,544,2)]
        assert len(caps)==87
        x=[(r,0,10 if i==86 else 0) for i,r in enumerate(caps)]
        vals=list(all_ends(F('5.7809'),x,F(1,400)))
        assert all(l>-1 for l,h in vals)
        assert 1-caps[-1]**2 < F('.0862')
        assert prod(caps)<F('.009')
        assert F('.93')**2>F('.0862')*F('10.0025')
        print('PASS conditional one-spike test, start and terminal lower bound times 1e6',
              j,vals[-1][0]*10**6//1)
    print('PASS no stationary values inferred from hypothetical budgets')
