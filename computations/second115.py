"""Second derivative test, conditional on the input jet bounds in the note.

Run in the edition root. Importing norm115 also reruns its comparison tests.
No physical orbit values at the tested indices are used.
"""
from norm115 import Q, R, C, H, q, K0, K1, b0, b1, lo, hi, falling, root
from functools import lru_cache

if not __debug__:
    raise SystemExit("Assertions are required")

scale = falling(227, 2)
ratio = Q(228, 226)
Cmax = Q(".056")


def U(n, J):
    m = n-2
    low = 1+(2*K0/b1 if n % 2 == 0 else 0)
    high = 1+(2*K1/b0 if n % 2 == 0 else 0)
    u = low+Q(577, m)+Q(206000, m*(m-1))
    v = high+Q(578, m)+Q(206100, m*(m-1))
    u += sum(lo[j]/falling(m, j) for j in range(3, J))
    v += sum(hi[j]/falling(m, j) for j in range(3, J))
    return u, v


@lru_cache(None)
def G(n):
    l, u = H(n)
    return l/C, u/C


assert 238*Cmax*G(240)[1] < 1
assert lo[3] > 56*10**6 and lo[4] > 13*10**9
assert (179500**2 < 576*56*10**6 and 114000**2 < 13*10**9)
assert Q("15.3")*scale < 790000 < 206000+2*179500+2*114000

for J, chosen, baseline, improved, optlo, opthi, cap in (
        (11, ".052158", "10.22", "13.60", ".052154", ".052165", "13.62"),
        (34, ".055361", "8.05", "14.40", ".055358", ".055368", "14.42")):
    for n in range(231, 240):
        assert (U(n, J)[0]-Cmax*G(n)[1])*falling(n-2, 2) > Q("15.3")*scale
    u0, u1 = U(229, J)
    v0, v1 = U(230, J)
    f0, f1 = G(229)
    g0, g1 = G(230)
    assert C*f0-u1 > Q(baseline) and ratio*(v0-Cmax*g1) > 0
    assert ratio*(v0-C*g1) > Q(baseline)
    assert Q(optlo) < (u0+ratio*v0)/(f1+ratio*g1)
    assert (u1+ratio*v1)/(f0+ratio*g0) < Q(opthi)
    assert C < Q(optlo) < Q(chosen) < Q(opthi) < Cmax
    assert Q(chosen)*f0-u1 > Q(improved)
    assert ratio*(v0-Q(chosen)*g1) > Q(improved)
    assert ratio*(f1*v1-g0*u0)/(f0+ratio*g0) < Q(cap) < Q("15.3")
    print("PASS second derivative J", J, "baseline >", baseline,
          "chosen", chosen, ">", improved, "optimal C in", optlo, opthi,
          "optimal radius <", cap)

# A priori norm of the unit-amplitude geometric direction.
# Consecutive ratio of s_n G(n) < A/(R(n-3)) < 1/2.
assert 2*q*q/(R*226) < Q(1, 2)
lower = upper = 0
for n in range(229, 243):
    u, v = G(n)
    s = Q(falling(n-2, 2), scale)
    lower += (s*u)**2
    upper += (s*v)**2
upper += Q(4, 3)*(G(243)[1]*falling(241, 2)/scale)**2
assert Q("1023.78") < root(lower)[0] <= root(upper)[1] < Q("1023.79")
print("PASS geometric direction norm between 1023.78 and 1023.79")
print("Jet matching and the physical norm estimate remain external inputs.")
