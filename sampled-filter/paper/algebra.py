"""Exact local algebra for the sharpness proof. Requires only Python 3.10+."""
from dataclasses import dataclass
from fractions import Fraction as F

if not __debug__:
    raise SystemExit("Enable assertions")


@dataclass(frozen=True)
class Jet:
    """A + B x + C Z modulo all terms of total degree two and higher."""
    a: F
    b: F = F(0)
    c: F = F(0)

    def __add__(self, other):
        v = lift(other)
        return Jet(self.a+v.a, self.b+v.b, self.c+v.c)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.a, -self.b, -self.c)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return lift(other) - self

    def __mul__(self, other):
        v = lift(other)
        return Jet(self.a*v.a, self.a*v.b+self.b*v.a, self.a*v.c+self.c*v.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        v = lift(other)
        r = F(1) / v.a
        return self * Jet(r, -v.b*r*r, -v.c*r*r)


def lift(value):
    return value if isinstance(value, Jet) else Jet(F(value))


x, Z = Jet(F(0), F(1)), Jet(F(0), c=F(1))
a, t, u, Q = F(2,5), F(1,20), F(3,20), F(63,3200)
b = 1-a
assert u*t-t*t/2 == F(1,160)
assert t*Q/3 == F(21,64000)
assert 2*Q/(27*t) == F(7,240)
U, V = Q*x/3+9*t*Z/2, Q*x/3-7*t*Z/2


def arc(length, phase, initial, terminal, expected):
    m = (length+initial-terminal)/2
    center = length/2 - length*(initial+terminal)/(4*m)
    left, right = center-m/2, center+m/2
    # Check speed and height by integrating the three accelerations.
    assert initial + length - 2*m == terminal
    assert initial*length + length*length/2 - 2*m*(length-center) == lift(0)
    assert (left.a, right.a) == expected
    assert 0 < left.a < right.a < length

    def cubic(y):
        return (y-left)*(y-right)*((1+phase*x)/2+x*(y+left+right)/6)

    # Its quadratic and cubic coefficients fix curvature.
    assert (1+phase*x)/2+x*(left+right)/6 - x*(left+right)/6 == (1+phase*x)/2
    assert left.a*right.a/2 == Q
    return cubic(0), cubic(length)


L, M = arc(a, 0, -u+U, u+V, (F(7,40), F(9,40)))
X, Y = arc(b, a, u+V, -u+U, (F(3,40), F(21,40)))
assert t < F(7,40)
assert L == Q+Q*a*x/3-(65*U+63*V)/160
assert M == Q+2*Q*a*x/3+(63*U+65*V)/160
assert X == Q+Q*(a+b/3)*x-(7*U+25*V)/160
assert Y == Q+Q*(a+2*b/3)*x+(25*U+7*V)/160
assert M == X and Y == (1+x)*(L+t*Z)
print("PASS two-variable first jets, both contact arcs, density rescaling and anchor matches")

q, small, large = F(3,32), F(1,4), F(3,4)
roots = (small, large)
sides = (1, -1)


def K(v):
    return q-v*(1-v)/2


def P1(v):
    return q*v+(v**3-v)/6


def dP1(v):
    return q+(3*v*v-1)/6


def P2(v):
    return q*v/2+(v**4-v)/24


assert all(K(w) == 0 for w in roots)
assert F(1,2) + 2*sum(s*(w-w*w/2) for s,w in zip(sides, roots)) == 0
first = [-P1(w)/(w-F(1,2)) for w in roots]
assert first == [-F(1,16)]*2
second = [-(p*p/2+dP1(w)*p)/(w-F(1,2)) for p,w in zip(first, roots)]
response = 2*sum(s*(1-w)*p for s,w,p in zip(sides, roots, first))
second_response = 2*sum(s*((1-w)*p2-p1*p1/2)
                        for s,w,p1,p2 in zip(sides, roots, first, second))
assert response == -F(1,16)
assert second_response == F(1,192)
weight = [-2*s*(1-w)/(w-F(1,2)) for s,w in zip(sides, roots)]
assert weight == [6, 2]
curvature = sum(k*P2(w) for k,w in zip(weight, roots))
assert curvature == F(11,256)
assert -second_response/sum(weight) == -F(1,1536)
assert -curvature/sum(weight) == -F(11,2048)
print("PASS integer middle loss, both first root shifts, quadratic response and correction")

# After clearing the positive denominator, the division is an identity
# (1/2+2x)^2 = (1/2+x)(1/2+3x)+x^2. Three exact values suffice at degree 2.
for x0 in map(F, (0, 1, 2)):
    assert (F(1,2)+2*x0)**2 == (F(1,2)+x0)*(F(1,2)+3*x0)+x0**2
print("PASS two-mode subtraction and nonlinear residue")

