"""Line checks for the signed Jensen separation, identifiability and boundary regimes.
Uses exact integer polynomials, rational interval signs and FLINT root enclosures.
No input files and no assumed physical observations.
"""
from fractions import Fraction as Q
from math import factorial as fact, comb, prod
from itertools import combinations_with_replacement
from flint import fmpz_poly as Poly, arb as B, ctx

if not __debug__:
    raise ValueError("assertions must be enabled")

ctx.dps = 140
X = Poly([0, 1])

def jensen(a, n):
    p = X**n
    for c in a:
        p += c*p.derivative()
    return p

def ordered(p):
    vals = []
    for z, m in p.complex_roots():
        assert z.imag.contains(0)
        # Conjugacy and isolation preclude a separate nonreal partner.
        if not z.real.contains(0):
            assert m == 1
        vals.extend([z.real]*m)
    vals.sort(key=float)
    assert len(vals) == p.degree()
    for x, y in zip(vals, vals[1:]):
        assert x < y or x == y == 0
    return vals

def relative(vals, n):
    for x, y in zip(vals, vals[1:]):
        if x == y == 0:
            continue
        assert n*n*(y-x)**2 > 3*max(x*x, y*y)

def gapcheck():
    num = mixed = 0
    for n in range(3, 26):
        for m in range(1, n-1):
            # The differential equation and the corrected square completion.
            alpha = n-m
            L = Poly(jensen([-1]*m, n).coeffs()[alpha:])
            L1 = L.derivative()
            assert X*L1.derivative()+(alpha+1-X)*L1+m*L == 0
            u = X-alpha-1
            assert -u*u+4*u+4*(m-1)*X == (
                4*((m-1)*(n+2)+1)-(X-(alpha+1+2*m))**2)
            assert (m-1)*(n+2)+1 < n*n
            assert L[m-1] == -m*n
        assert Q(3, 2)*n-1 > 0 and 3*(Q(3, 2)*n-1)**2 >= 4*n*n
        lists = [
            [1]*(n-2), [-1]*(n-2), [0]*(n-2), [(-1)**i for i in range(n-2)],
            [7*(-2)**i for i in range(n-2)],
            [(-1)**i*(10**20+i) for i in range(n-2)],
        ]
        if n <= 7:
            lists.extend(combinations_with_replacement([-4, -1, 0, 1, 5], n-2))
        for a in lists:
            p = jensen(a, n)
            vals = ordered(p)
            assert sum(1 for v in vals if v == 0) >= 2
            relative(vals, n)
            # The full-list displacements must all fit a single common interval.
            tail = [2, -3, 1]
            full = ordered(jensen([*a, *tail], n))
            lo = -n*sum(max(0, t) for t in tail)
            hi = n*sum(max(0, -t) for t in tail)
            guard = B("1e-55")
            for c, b in zip(full, vals):
                assert lo-guard < c-b < hi+guard
            best = min((v-u).upper() for u, v in zip(full, full[1:]))
            assert best < hi-lo+guard
            for x, y in zip(full, full[1:]):
                if (y-x).lower() <= best:
                    assert abs(x+y) < 3*n*(hi-lo)
            num += 1
            mixed += int(min(a)<0<max(a))
    print("PASS signed Jensen spacings and common displacement intervals",num,"mixed",mixed)

def elementary(a):
    c = [1]
    for v in a:
        c = [c[0]]+[x+v*y for x,y in zip(c[1:],c)]+[c[-1]*v]
    return c

def interval(c, lo, hi):
    # Univariate power basis on an entirely negative interval.
    assert lo < hi < 0
    low = high = 0
    for i, a in enumerate(c):
        x, y = a*lo**i, a*hi**i
        low += min(x,y)
        high += max(x,y)
    return low, high

def polysign(c, lo, hi):
    x,y = interval(c,lo,hi)
    assert x > 0 or y < 0
    return 1 if x > 0 else -1

def supportcheck():
    # Given N-1 exact nonzero entries, M(u,z)=exp(uz) prod(1+a_i z)
    # has unchanged log coefficients at orders 2..N. A nonzero root of
    # W(u)=[z^N]M forces the first N slots to agree with its truncation
    # at N-1. Bound the roots of the competitor by disjoint intervals.
    count = 0
    tol = Q(1,2**12)
    lo,hi = -2-tol,-2+tol
    for n in range(3, 21):
        D = 2**(4*n+20)
        for alt in (1,-1):
            head = sorted((alt**j)*j*D for j in range(1,n-1))
            e = elementary([*head,1])+[0]
            W = [Q(e[n-h],fact(h)) for h in range(n+1)]
            assert W[0] == 0
            assert prod(sum(x*t**h for h,x in enumerate(W)) for t in (lo,hi)) < 0
            # Q_u(x)=x^(N-1) M(u,-1/x) through z-degree N-1.
            def val(x):
                return [Q((-1)**h,fact(h))*sum((-1)**j * e[j] * x**(n-1-h-j)
                                         for j in range(n-h)) for h in range(n)]
            slots = sorted([(x-1,x+1) for x in head]+[(-1-4*tol,-1+4*tol)])
            for i,(a,b) in enumerate(slots):
                assert i == 0 or slots[i-1][1] < a
                assert polysign(val(a),lo,hi) * polysign(val(b),lo,hi) == -1
            assert Q(2-tol,2+4*tol) > Q(999,1000)
            count += 1
    print("PASS exact equal-data pairs of support N-1",count,"tail factor forced above 0.999")

def boundarycheck():
    count = 0
    for r in range(1,7):
        for t in (Q(1,10**7),Q(1,10**15)):
            # Repeated values at the exact threshold, both signs, repeated
            # high weights and two much smaller weights in the remainder.
            for sign in (1,-1):
                high=[Q(1,2)]*(r+1)
                low=[Q(1,8),Q(1,32)]
                budget = sum(1/b**2 for b in high)
                vals = [sign*t]+[3*t]*r
                a = [v-1 for v in vals]+[b*t for b in low]
                actual=sum((x/b)**2 for x,b in zip(a,high+low))
                assert actual < budget
                Z=sum(x*x*(1+x)**2 for x in a)
                mass=sum(x*x for x in a)
                assert 4*Z < 1
                # Exact squared version of mass-4Z > r(1+2sqrt Z)^2.
                diff=mass-4*Z-r*(1+4*Z)
                assert diff>0 and diff**2>16*r*r*Z
                left=sum((x/b)**2 for x,b in zip(a[-2:],low))
                assert left**2 < 16*budget**2*Z
                count += 1
    print("PASS exact weighted triggers including repeated and negative entries",count)
if __name__ == "__main__":
    gapcheck()
    supportcheck()
    boundarycheck()
