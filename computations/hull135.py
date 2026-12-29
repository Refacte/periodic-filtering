"""Exact finite optimized-debit envelope at one fixed end.

Budgets indexed left to right, B[i] caps the suffix sum starting at i,
including i. Supply nonnegative rational numbers. Floating point is rejected.
"""
from fractions import Fraction as F
from math import isqrt
from random import Random

from boxes133 import loss

assert __debug__


def weights(caps):
    """Return p, following products P and squared weights q."""
    assert caps and all(type(r) == F and 0 < r < 1 for r in caps)
    p = [F(0), *caps[1:]]
    P = [F(1)]*len(p)
    for i in reversed(range(len(p)-1)):
        P[i] = p[i+1]*P[i+1]
    q = [(1-r*r)*u*u for r, u in zip(p, P, strict=True)]
    return p, P, q


def hull(caps, budgets):
    """Return (q, slopes) in original forward order, arithmetic work linear."""
    assert len(caps) == len(budgets)
    assert all(type(t) in (F, int) and t >= 0 for t in budgets)
    n = len(caps)
    q = weights(caps)[2]
    vertices = [(F(0), F(0), n)]
    x = F(0)
    for i in range(n-1, -1, -1):
        x += q[i]
        y = budgets[i]
        while len(vertices) > 1:
            u, v, _ = vertices[-2]
            w, z, _ = vertices[-1]
            if (z-v)*(x-w) < (y-z)*(w-u):
                break
            vertices.pop()
        vertices.append((x, y, i))
    slopes = [None]*n
    for (u, v, j), (w, z, i) in zip(vertices, vertices[1:]):
        slopes[i:j] = [(z-v)/(w-u)]*(j-i)
    return q, slopes


def enclose(caps, budgets, bits=96):
    """Return dyadic-root based bounds, width at most 2**(-bits)."""
    assert type(bits) == int and bits > 0
    q, slopes = hull(caps, budgets)
    scale = 2**bits
    lo = hi = F(0)
    for w, z in zip(q, slopes, strict=True):
        k = isqrt(z.numerator*scale**2 // z.denominator)
        u = F(k, scale)
        lo += w*u
        hi += w*(u if u*u == z else u+F(1, scale))
    return lo, hi


def verify(caps, budgets):
    q, slopes = hull(caps, budgets)
    assert sum(q) == 1 and all(t > 0 for t in q)
    cost = F(0)
    for i in reversed(range(len(q))):
        assert slopes[i] >= 0
        if i:
            assert slopes[i-1] >= slopes[i]
        cost += q[i]*slopes[i]
        assert cost <= budgets[i]
        if not i or slopes[i-1] > slopes[i]:
            assert cost == budgets[i]
    lo, hi = enclose(caps, budgets)
    assert 0 <= hi-lo <= F(1, 2**96)
    return lo, hi


def sample(rng, n):
    caps = [F(rng.randint(1, 19), 20) for _ in range(n)]
    p, P, q = weights(caps)
    verify(caps, [F(rng.randrange(12), 8) for _ in caps])
    # A feasible path with free falls, resets and/or partial cap steps.
    xs = [0]+[F(rng.randrange(26), 20) for _ in caps]
    costs = [loss(xs[i], xs[i+1], r) for i, r in enumerate(caps)]
    budgets = [sum(costs[i:])+F(rng.randrange(3), 19) for i in range(n)]
    assert verify(caps, budgets)[1] >= xs[-1]
    # Exact rational witnesses, possibly zero slopes or redundant constraints.
    roots = sorted((F(rng.randrange(8), 4) for _ in caps), reverse=True)
    b = [z*z*w for z, w in zip(roots, q, strict=True)]
    budgets = [sum(b[i:])+(F(rng.randrange(20), 7) if i and roots[i-1] == roots[i] else 0)
               for i in range(n)]
    assert hull(caps, budgets)[1] == [z*z for z in roots]
    x = F(0)
    for i, r in enumerate(p):
        y = r*x+(1-r*r)*P[i]*roots[i]
        assert loss(x, y, caps[i]) <= b[i]
        x = y
    assert verify(caps, budgets) == (x, x)


if __name__ == '__main__':
    rng = Random(369)
    for _ in range(160):
        sample(rng, rng.randrange(1, 23))
    print("PASS 480 rational hull tests including 160 exact terminal witnesses")
    caps = [F(1, 2), F(4, 5)]
    assert verify(caps, [1, 0]) == (F(4, 5), F(4, 5))
    assert verify(caps, [1, 1]) == (F(1), F(1))
    assert verify(caps, [0, 2]) == (F(0), F(0))
    assert verify(caps[:1], [F(1, 4)]) == (F(1, 2), F(1, 2))
    print("PASS zero and redundant constraints, first-factor reset and boundary equality")
