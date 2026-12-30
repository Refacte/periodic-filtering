"""Exact rational breakpoint updates and certified endpoint intervals.

Run with Python >= 3.10, standard library and assertions.  The Real model in
Realtime.lean is the target specification. This Python code is an independent
executable realization, including a dyadic readout not covered by Lean.
"""
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import isqrt
from random import Random
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Assertions are required")


class Box(NamedTuple):
    a: int
    b: int


class Cell(NamedTuple):
    a: F
    b: F
    x: F
    y: F
    c: Box


def credit(c, q, scale):
    """c/scale plus sqrt(q), outward to adjacent multiples of 1/scale."""
    assert q >= 0 and isinstance(q, F)
    num = q.numerator * scale**2
    den = q.denominator
    h = isqrt(num // den)
    return Box(c.a + h, c.b + h + int(h*h*den != num))


class Scan:
    def __init__(self, width, start, bits=96):
        assert isinstance(width, (F, int)) and width >= 0
        assert isinstance(start, (F, int))
        assert isinstance(bits, int) and bits > 0
        self.scale = 2**bits
        self.B = F(width)
        self.base = F(start)
        self.p = self.X = F(1)
        self.s = self.cap = self.high = F(0)
        self.c = Box(0, 0)
        self.chain = deque()
        self.n = self.comparisons = self.drops = 0

    def cut(self, t, wall, left):
        L = self.chain
        while True:
            self.comparisons += 1
            assert L
            p = L.popleft() if left else L.pop()
            dx = t - p.x
            assert dx > 0 and 0 <= p.a <= p.b
            if (wall <= p.y + dx*p.b) if left else (p.y + dx*p.a <= wall):
                d = (wall - p.y)/dx
                assert p.a <= d <= p.b
                if left:
                    L.appendleft(p._replace(a=d))
                else:
                    L.append(p._replace(b=d))
                return d, credit(p.c, dx*dx*d, self.scale)
            self.drops += 1

    def step(self, r, b, q):
        """Advance one edge (multiplier, budget increment, prediction)."""
        assert all(isinstance(x, (F, int)) for x in (r, b, q))
        r, b, q = F(r), F(b), F(q)
        assert 0 < r < 1 and b >= 0
        self.n += 1
        self.p *= r
        self.s += b
        self.base = r*self.base + q
        l, u = self.s, self.s + self.B
        t = 1 / self.p**2
        assert self.high <= u and t > self.X
        end = self.cap + (u-self.high)/(t-self.X)
        self.chain.append(Cell(self.cap, end, self.X, self.high, self.c))
        a, w = self.cut(t, l, True)
        self.cap, self.c = self.cut(t, u, False)
        self.chain.appendleft(Cell(F(0), a, t, l, w))
        self.X, self.high = t, u
        assert self.drops + len(self.chain) == 2*self.n
        assert self.comparisons == self.drops + 2*self.n
        assert 0 <= self.c.b - self.c.a <= self.n
        return (self.base - self.p*self.c.b/self.scale,
                self.base - self.p*self.c.a/self.scale)


def exact_polygon(X, S, B):
    """Enumerate every subset of contacts and both walls on a short prefix."""
    n = len(X)-1
    assert 1 <= n <= 8
    for sides in product((0, 1, -1), repeat=n-1):
        nodes = [(0, S[0])]
        nodes += [(i, S[i] + (B if wall == 1 else 0))
                  for i, wall in enumerate(sides, 1) if wall]
        nodes.append((n, S[n]+B))
        Y = [S[0]]
        for (i, a), (j, b) in zip(nodes, nodes[1:]):
            if b < a:
                break
            d = (b-a)/(X[j]-X[i])
            Y += [a+d*(X[k]-X[i]) for k in range(i+1, j+1)]
        if len(Y) != n+1 or any(y < s or y > s+B for s, y in zip(S, Y)):
            continue
        slopes = [(Y[i+1]-Y[i])/(X[i+1]-X[i]) for i in range(n)]
        if all((slopes[i] <= slopes[i-1] or Y[i] == S[i]+B) and
               (slopes[i] >= slopes[i-1] or Y[i] == S[i])
               for i in range(1, n)):
            return Y
    raise AssertionError("failed to find a candidate")


def short_case(B, z, rows, bits):
    a = Scan(B, z, bits)
    X, S, p, base = [F(1)], [F(0)], F(1), z
    for r, b, q in rows:
        lo, hi = a.step(r, b, q)
        p *= r
        base = r*base + q
        X.append(1/p**2)
        S.append(S[-1]+b)
        Y = exact_polygon(X, S, B)
        check = Box(0, 0)
        higher = a.scale * 2**64
        for i in range(a.n):
            v = (X[i+1]-X[i])*(Y[i+1]-Y[i])
            check = credit(check, v, higher)
        assert (base-p*check.b/higher <= hi and lo <= base-p*check.a/higher)
        assert lo <= hi <= lo + a.n*p/a.scale
    return a


def regression():
    results = []
    # Ties, both walls coincident, exact zero budgets, widely differing widths.
    for B, rises, multipliers in product(
            (F(0), F(1, 3), F(8)), product((F(0), F(1)), repeat=4),
            ((F(1, 2),)*4, (F(5, 6), F(7, 8), F(1, 9), F(4, 7)))):
        rows = list(zip(multipliers, rises, (F(-1), F(2), F(-3), F(4))))
        results.append(short_case(B, F(1, 2), rows, 48))
    rng = Random(378)
    for _ in range(72):
        rows = [(F(rng.randrange(1, 18), 18), F(rng.randrange(0, 16), 7),
                 F(rng.randrange(-10, 11), 9)) for _ in range(6)]
        results.append(short_case(F(rng.randrange(0, 20), 13), F(-5, 7), rows, 96))
    print("PASS independent contact enumeration", len(results), "inputs",
          sum(s.n for s in results), "endpoints")
    for B, mode, n in [(0, 0, 4096), (1, 1, 4096), (7, 2, 4096), (2, 3, 4096)]:
        a = Scan(B, 0)
        for j in range(1, n+1):
            r = F(j, j+1)  # X[j]=(j+1)^2
            b = (0, int(j % 11 == 0)*12, 2*j+1, j*j)[mode]
            a.step(r, b, F(1 if j % 2 else -1, j))
        print("PASS order", mode, "rows", a.n, "cells", len(a.chain),
              "drops", a.drops, "tests", a.comparisons)


if __name__ == "__main__":
    regression()
