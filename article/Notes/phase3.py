"""Third coefficient of the inverse phase via differentiated critical chains.

Requires python-flint, assertions and the phasepoly.py supplement.
Pass an Arb ball for t. The first parameter derivatives below are ordinary
derivatives, so the cubic Taylor coefficient includes factorial divisors.
"""
from functools import lru_cache
from math import comb, factorial

from flint import arb, ctx
from phasepoly import B, C, P, Q, U

if not __debug__:
    raise RuntimeError("Enable assertions for the coefficient certificate")

M, N, LEVEL = 32, 1024, 12
PREC = 384
TAIL = Q(48 * 10**10, N * 128**26)
ctx.prec = PREC


def ball(q):
    return arb(q.numerator) / q.denominator


def tail_multiplier(h, k, l):
    """h, k, l bound the derivatives times |x|, |x|^3, |x|^5."""
    return 100 * (1 + 136*h + 2*68**2*h*h + 4*68*k
                  + Q(8*68**3, 6)*h**3 + 8*68**2*h*k + Q(32*68, 6)*l)


def check_coefficients():
    assert C(3) == Q(863, 60480) and B(3) == -Q(275, 24192)
    assert C(4) == -Q(33953, 3628800)
    y = Q(5, 8)
    norm = Q(4)
    for j in range(4):
        for i in range(M+2-2*j):
            assert U(i, j, M) == 0
        for i in range(1, M+1-2*j):
            factor = 1 + sum(comb(i, a) / (2*y)**a for a in range(4))
            norm += abs(P(i, j)) * y**i * factor
    assert norm < 100
    assert tail_multiplier(4, 64, 3072) < 10**10
    assert tail_multiplier(48, 147456, 3*64**2*48**3) < 10**14
    assert 8*128 == N and TAIL < Q(8, 10**47)
    return norm


check_coefficients()


def layer(x, j, d):
    """The dth spatial derivative of [v^j](H_v(x)+P_v(x))."""
    a = arb(0)
    for i in range(M-2*j, d-1, -1):
        a = a*x + ball(P(i, j) * comb(i, d) * factorial(d))

    def inverse_power(n):
        return (-1)**d * factorial(d) * comb(n+d-1, d) / x**(n+d)

    if d == 0:
        logarithm = abs(x).log()
    else:
        logarithm = (-1)**(d-1) * factorial(d-1) / x**d
    a -= ball(2 * B(j)) * logarithm
    for r in range(j+1):
        a += ball(C(j-r)*Q(2*(-1)**r, 2*r+1)) * inverse_power(2*r+1)
        if r:
            a += ball(B(j-r)*Q((-1)**r, r)) * inverse_power(2*r)
    return a


def third(x, h, k, l):
    """Compose at the moving site and extract the cubic coefficient."""
    return (layer(x, 3, 0) + h*layer(x, 2, 1)
            + (h*h*layer(x, 1, 2) + k*layer(x, 1, 1))/2
            + (h**3*layer(x, 0, 3) + 3*h*k*layer(x, 0, 2)
               + l*layer(x, 0, 1))/6)


@lru_cache(maxsize=1)
def forward(precision):
    """The left endpoint is independent of the significand."""
    assert precision == ctx.prec
    x, h, k, l = arb(-1), arb(0), arb(0), arb(0)
    for _ in range(N):
        x, h, k, l = (x + x*x/2, (1+x)*h + arb(1)/2,
                      (1+x)*k + h*h, (1+x)*l + 3*h*k)
    assert x < 0 and -x < arb(4)/N
    return third(x, h, k, l)


def xi3(t):
    """Certified Xi_3(t) for a real significand in [1,2]."""
    if ctx.prec < PREC:
        raise ValueError("Use at least 384 bits of Arb precision")
    t = arb(t)
    y = 2 * (t * (1 << (LEVEL-2))).exp() + arb(-1, 1)
    h, k, l = arb(0, 1), arb(0, 1), arb(0, 2)
    for _ in range(LEVEL + N):
        y = (2*y-1).sqrt()
        h = (h-arb(1)/2)/y
        k = (k-h*h)/y
        l = (l-3*h*k)/y
    x = y-1
    assert 0 < x < arb(4)/N
    return third(x, h, k, l) - forward(ctx.prec) + arb(0, ball(TAIL).upper())


if __name__ == "__main__":
    print("Residual norm below", ball(check_coefficients()).upper())
    print("Real tail", ball(TAIL))
    lo, hi = xi3(1), xi3(2)
    assert lo.overlaps(hi)
    print("Xi_3 at 1", lo)
    print("Xi_3 at 2", hi)
    for j in range(1, 8):
        print("alpha", Q(j, 8), xi3((arb(2).log()*j/8).exp()))
    print("PASS polynomial, derivative tails and periodic boundary")
