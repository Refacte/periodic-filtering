"""Fourier extrema of the third inverse-phase coefficient.

Run alongside phasepoly.py and phase3.py with assertions enabled.
The discrete transform uses only interval operations at exact grid phases.
"""
from phase3 import arb, ctx, ball, xi3, Q, PREC

if not __debug__:
    raise RuntimeError("Enable assertions for the Fourier certificate")

N = 128
ERROR = Q(1, 10**48)


def transform():
    ctx.prec = PREC
    step = 2 * arb.pi() / N
    cosine = [(step*i).cos() for i in range(N)]
    sine = [(step*i).sin() for i in range(N)]
    values = [xi3((arb(2).log()*i/N).exp()) for i in range(N)]
    a, b = [], []
    for j in range(N//2):
        a.append(sum(values[i]*cosine[(i*j) % N] for i in range(N))/(N//2))
        b.append(sum(values[i]*sine[(i*j) % N] for i in range(N))/(N//2))
    a[0] /= 2
    return a, b


def evaluate(a, b, alpha, order):
    """True derivative divided by (2*pi)^order, enclosing alias and tail."""
    assert 0 <= order <= 2
    theta = 2*arb.pi()*alpha
    total = a[0] if order == 0 else arb(0)
    for j in range(1, N//2):
        angle = j*theta + order*arb.pi()/2
        total += j**order * (a[j]*angle.cos() + b[j]*angle.sin())
    return total + arb(0, ball(ERROR).upper())


def extremum(a, b, left, right, direction):
    assert direction*evaluate(a, b, ball(left), 1) > 0
    assert direction*evaluate(a, b, ball(right), 1) < 0
    for _ in range(94):
        mid = (left + right)/2
        value = direction*evaluate(a, b, ball(mid), 1)
        if value > 0:
            left = mid
        else:
            assert value < 0
            right = mid
    x = ball(left).union(ball(right))
    assert direction*evaluate(a, b, x, 2) < 0
    return x, evaluate(a, b, x, 0)


def independence():
    """Check the four differences after subtracting the row at t = 1."""
    from itertools import permutations
    from jet import coefficient
    from phasefast import profile
    from phase2 import xi2

    def as_ball(bounds):
        lo, hi = bounds
        return ball(lo).union(ball(hi))

    def row(t):
        alpha = ball(t).log() / arb(2).log()
        return (as_ball(profile(t, 150)) + alpha,
                as_ball(coefficient(t, 60, 360)),
                xi2(ball(t)), xi3(ball(t)))

    base = row(Q(1))
    samples = (Q(9,8), Q(5,4), Q(3,2), Q(7,4))
    rows = [[x-y for x, y in zip(row(t), base)] for t in samples]
    total = arb(0)
    for p in permutations(range(4)):
        inversions = sum(p[i] > p[j] for j in range(4) for i in range(j))
        term = arb((-1)**inversions)
        for i, j in enumerate(p):
            term *= rows[i][j]
        total += term
    assert ball(Q('-2.050e-47')) < total < ball(Q('-2.049e-47'))
    print("Independence determinant", total)


def run():
    assert Q(8*10**28*(7*64)**3, 22**64) < ERROR
    a, b = transform()
    for j in range(4):
        print("Harmonic", j, a[j], b[j])
    amplitude = (a[1]*a[1] + b[1]*b[1]).sqrt()
    assert ball(Q('1.4528e-10')) < amplitude < ball(Q('1.4529e-10'))
    print("First amplitude", amplitude)
    for k in range(3):
        remainder = sum((abs(a[j])+abs(b[j]))*j**k for j in range(2, N//2))
        remainder += ball(ERROR)
        assert 100*remainder < amplitude
        assert remainder < ball(Q('2.38e-15'))
        print("Higher modes and interpolation", k, remainder)
    x, value = extremum(a, b, Q(1,2), Q(1), 1)
    assert abs(x-ball(Q('.7271028392242058769687'))) < ball(Q('1e-22'))
    assert ball(Q('-.06321610343907608261304171')) < value
    assert value < ball(Q('-.06321610343907608261304170'))
    print("Maximum", x, value)
    x, value = extremum(a, b, Q(0), Q(1,2), -1)
    assert abs(x-ball(Q('.2271039265341822839058'))) < ball(Q('1e-22'))
    assert ball(Q('-.06321610372965002347520991')) < value
    assert value < ball(Q('-.06321610372965002347520990'))
    print("Minimum", x, value)
    independence()
    print("PASS third coefficient extrema, derivative dominance and independence")


if __name__ == "__main__":
    run()
