"""Exact interval excess tests for independent deficit boxes.

Requires nonnegative rational endpoints, a known zero predecessor and rational
caps in (0,1). No numerical stationary solve or physical inputs are supplied.
"""
from fractions import Fraction as F
from math import isqrt
from random import Random

from boxes133 import debit, loss

assert __debug__


def alpha(r):
    return (1-r)/(1+r)


def threshold(a, bits=64, terms=48):
    """Rational lower and upper bounds for H_a(1)."""
    assert type(a) == F and 0 < a < 1 and bits >= 1 and terms >= 1
    z = 1-a*a
    base = 2**bits
    s = F(isqrt(z.numerator*base**2 // z.denominator), base)
    t = min(F(1), s+F(1, base))
    # s <= sqrt(1-a^2) <= t. The logarithm is twice atanh(sqrt(1-a^2)/(1+a)).
    def poly(q):
        return 2*sum(q**(2*j+1)/(2*j+1) for j in range(terms))
    q = t/(1+a)
    tail = 2*q**(2*terms+1)/((2*terms+1)*(1-q*q))
    lo = (z+s-a*a*(poly(q)+tail))/2
    hi = (z+t-a*a*poly(s/(1+a)))/2
    return max(z/2, lo), hi


def suffixes(a, steps):
    """Yield worst box excess at each end, including the empty interval."""
    assert type(a) == F and 0 <= a < 1
    previous = (0, 0)
    values = (F(0), F(0))
    for r, box in steps:
        assert type(r) == F and 0 < r < 1 and len(box) == 2 and 0 <= box[0] <= box[1]
        values = tuple(max(F(0), max(v+loss(x, y, r)-a*a*alpha(r)
                           for x, v in zip(previous, values, strict=True))) for y in box)
        previous = box
        yield max(values)


def witness():
    # Ramp, then a sampled arc on a constant finite mesh. Total arc cap excess
    # bounds every interval since ramp excess <= 0 and arc cap excess >= 0.
    a = F(3, 5)
    lo, hi = threshold(a)
    assert F("0.52224978803") < lo <= hi < F("0.52224978805")
    r, ramp, arc = F(187, 188), 1800, 206
    u = r**(-arc)
    terminal = a*(u+1/u)/2 - a*r**ramp/u
    cap = a*a*((u*u-1)/4-arc*alpha(r))
    assert (1/r**2-1)/4 >= alpha(r) and terminal > 1
    assert hi < cap < lo+F(1, 10000)
    print("PASS rational witness at a=3/5, terminal > 1 with excess < B+1/10000")


def compare():
    rng = Random(365366)
    tests = 0
    for _ in range(80):
        n = rng.randrange(1, 12)
        a = F(rng.randrange(0, 10), 10)
        caps = [F(rng.randrange(1, 32), 32) for _ in range(n)]
        boxes = [(0, 0)]+[tuple(sorted(F(rng.randrange(19), 16) for _ in range(2)))
                         for _ in range(n)]
        steps = zip(caps, boxes[1:], strict=True)
        vals = list(suffixes(a, steps))
        assert len(vals) == n
        for m, v in enumerate(vals, 1):
            brute = max(debit(boxes[l:m+1], caps[l:m]) -
                        a*a*sum(map(alpha, caps[l:m])) for l in range(m+1))
            assert v == brute
            tests += 1
    print("PASS all suffixes vs fresh box programs", tests)


if __name__ == "__main__":
    witness()
    compare()
    for k in (370, 371):
        caps = [F(i-21, i+3) for i in range(k, k+362+2, 2)]
        a = F(3, 5)
        costs = list(suffixes(a, ((r, (a, a)) for r in caps)))
        assert max(costs) < threshold(a)[0]
        assert debit([(0, 0)]+[(a, a)]*len(caps), caps) > 1
    print("PASS two physical-cap examples on abstract deficits")
