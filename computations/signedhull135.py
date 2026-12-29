"""Signed stationary prediction, exact rational hulls and all affine ends.

No physical budgets are presumed. Budgets here cap the negative-part squared
prediction error divided by 1-r**2, summed over each specified suffix.
"""
from fractions import Fraction as F
from math import isqrt
from random import Random

assert __debug__


def rat(x):
    return type(x) in (int, F)


def solve(caps, budgets):
    """Return q and exact rational slopes for a fixed end. No first reset."""
    assert caps and len(caps) == len(budgets)
    assert all(rat(b) and b >= 0 for b in budgets)
    n = len(caps)
    q = [None]*n
    v = [(F(0), F(0), n)]
    p = F(1)
    for i in reversed(range(n)):
        r = caps[i]
        assert type(r) == F and 0 < r < 1
        q[i] = (1-r*r)*p*p
        p *= r
        x, y = 1-p*p, budgets[i]
        while len(v) >= 2:
            s, t, _ = v[-2]
            u, w, _ = v[-1]
            if (w-t)*(x-u) < (y-w)*(u-s):
                break
            v.pop()
        v.append((x, y, i))
    slopes = [None]*n
    for (s, t, hi), (u, w, lo) in zip(v, v[1:]):
        slopes[lo:hi] = [(w-t)/(u-s)]*(hi-lo)
    return q, slopes


def roots(z, bits):
    """Dyadic lower and upper endpoint for sqrt(z)."""
    scale = 2**bits
    lo = F(isqrt((z.numerator*scale**2)//z.denominator), scale)
    return lo, lo if lo*lo == z else lo+F(1, scale)


def minimum(z0, caps, predictions, budgets, bits=96):
    """Enclose the least terminal value over all admitted errors."""
    assert rat(z0) and type(bits) == int and bits > 0
    q, slopes = solve(caps, budgets)
    z = F(z0)
    for r, d in zip(caps, predictions, strict=True):
        assert rat(d)
        z = z*r+d
    lo = hi = z
    for w, s in zip(q, slopes, strict=True):
        left, right = roots(s, bits)
        lo -= w*right
        hi -= w*left
    return lo, hi


def affine(z0, steps, a, B):
    """Yield j, u, v for the exact minimum u-sqrt(v) at each end."""
    assert rat(z0) and rat(a) and rat(B) and a >= 0 and B >= 0
    z, j = F(z0), 0
    p, T, S = [F(1)], [F(1)], [F(0)]
    for m, (r, d) in enumerate(steps, 1):
        assert type(r) == F and 0 < r < 1 and rat(d)
        z = r*z+d
        p.append(p[-1]*r)
        T.append(1/p[-1]**2)
        S.append(S[-1]+a*a*(1-r)/(1+r))

        def g(i):
            return (B+S[m]-S[i])/(T[m]-T[i])
        while j+1 < m and g(j+1) <= g(j):
            j += 1
        P = p[m]/p[j]
        yield j, z-a*(P-p[m]), (1-P*P)*(B+S[m]-S[j])


def test(caps, d, a, B, z0):
    s = F(0)
    S = [s]
    T = [F(1)]
    for m, (j, u, v) in enumerate(affine(z0, zip(caps, d, strict=True), a, B), 1):
        r = caps[m-1]
        s += a*a*(1-r)/(1+r)
        S.append(s)
        T.append(T[-1]/(r*r))
        budgets = [B+s-t for t in S[:-1]]
        assert j == -min((budgets[i]/(T[-1]-T[i]), -i) for i in range(m))[1]
        lo, hi = minimum(z0, caps[:m], d[:m], budgets)
        l, h = roots(v, 96)
        assert lo <= u-l and hi >= u-h
        # Independent verification of the symbolic slopes for all indices.
        q, slopes = solve(caps[:m], budgets)
        for i in range(m):
            if i < j:
                assert q[i]*slopes[i] == S[i+1]-S[i]
            else:
                assert slopes[i] == budgets[j]*T[-1]/(T[-1]-T[j])
    return len(caps)


def exact(rng, caps, d, z0):
    n = len(caps)
    # Choose rational roots and generate a feasible minimizer.
    t = sorted((F(rng.randrange(6), 4) for _ in caps), reverse=True)
    budgets = [None]*n
    error = [None]*n
    p, cost = F(1), F(0)
    for i in reversed(range(n)):
        r = caps[i]
        error[i] = -(1-r*r)*p*t[i]
        cost += error[i]**2/(1-r*r)
        budgets[i] = cost+(F(1) if i and t[i] == t[i-1] else 0)
        p *= r
    z = F(z0)
    for i, r in enumerate(caps):
        z = r*z+d[i]+error[i]
    assert minimum(z0, caps, d, budgets) == (z, z)


if __name__ == "__main__":
    rng = Random(370)
    count = 0
    for _ in range(100):
        caps = [F(rng.randint(1, 19), 20) for _ in range(rng.randint(1, 19))]
        d = [F(rng.randrange(-2, 3), 5) for r in caps]
        z0 = F(rng.randrange(-5, 8), 4)
        a, B = F(rng.randrange(8), 9), F(rng.randrange(8), 11)
        count += test(caps, d, a, B, z0)
        exact(rng, caps, d, z0)
    caps = [F(1, 2)]*8
    for a, B in [(0, 0), (1, 0), (0, 1), (1, 1)]:
        count += test(caps, [0]*len(caps), a, B, 0)
    print("PASS moving index vs all starts and fresh hulls", count)
    print("PASS rational signed optimizers", 100)
    # Illustrative sufficient bounds only. No physical residual input.
    for start in (370, 371):
        caps = [F(i-21, i+3) for i in range(start, 544, 2)]
        z0 = F("5.7809")
        for a, B in [(F("1.0602"), 0), (0, F("1.1044"))]:
            vals = list(affine(z0, ((r, 0) for r in caps), a, B))
            assert len(vals) == 87
            assert all(u+1 > 0 and (u+1)**2 > v for j, u, v in vals)
    print("PASS first-block sufficient targets, zero prediction, physical caps only")
