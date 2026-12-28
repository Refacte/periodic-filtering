"""Exact comparisons for the norm tests. No evaluation of the physical remainder.

Run under Python 3.10+ with assertions enabled, in the edition root.
Inputs: exact model decimals in diag114-34.txt, outward coarsenings
of the certified constants K and L in endpoint111.log.
"""
from fractions import Fraction as Q
from math import comb, factorial, isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions are required")

p = Q("3.14159265358979323846264338327950288")
q = Q("3.14159265358979323846264338327950289")
R, C = Q(".202895118378028313"), Q(".0485")
K0, K1 = Q("241.725"), Q("241.726")
L0, L1 = Q("4503064022.213"), Q("4503064022.215")
b0, b1 = L0-K1, L1-K0


def atan(d, count):
    return sum(Q((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(count))


# Machin formula and alternating odd and even partial sums.
assert p < 16*atan(5, 32)-4*atan(239, 33)
assert q > 16*atan(5, 33)-4*atan(239, 32)
rows = []
for line in Path("diag114-34.txt").read_text(encoding="utf8").splitlines():
    s = line.split()
    if s and s[0] == "amplitudes":
        assert len(s) == 4 and int(s[1]) == len(rows)
        rows.append((Q(s[2]), Q(s[3])))
assert len(rows) == 34


def h(n, j):
    l, r = rows[j]
    return -(-1)**j*l-(-1)**n*r


def falling(m, j):
    return factorial(m)//factorial(m-j)


for n in (230, 231):
    for j in range(34):
        assert h(n, j) > 0
        assert (229-j)*R*h(n+1, j) > 4*q*q*h(n, j)
    low = L0 + (K0 if n % 2 == 0 else -K1)
    high = L1 + (K1 if n % 2 == 0 else -K0)
    assert -1 < low-h(n, 0)/p < high-h(n, 0)/q < 1
    assert h(n, 0)/q > 4503000000
for n in range(229, 236):
    # The j=0 term decreases as pi increases. Use the mixed lower bound.
    lower = h(n, 0)/q + sum(
        2**j*p**(2*j-1)*h(n, j)/falling(n-2, j) for j in range(1, 34))
    assert lower > 145*10**9
    assert n != 233 or lower > 151*10**9
    # The original one-endpoint lower bound is valid on this finite range too.
    assert 2*h(n, 1)*p*p > (n-2)*h(n, 0)
print("PASS pi, parity, Delta, doublings, mixed scale and finite scale derivative")


def coeff(n, j, pi, b):
    return 2**j*pi**(2*j-1)*h(n, j)/b


def envelope(j, pi, b, op):
    return op(coeff(n, j, pi, b) for n in (230, 231))


lo = [None]+[envelope(j, p, b1, min) for j in range(1, 34)]
hi = [None]+[envelope(j, q, b0, max) for j in range(1, 34)]
a = [1]+[x//1 for x in lo[1:]]
assert all(0 < a[j] <= lo[j] <= hi[j] < Q("1.001")*a[j] for j in range(1, 34))
assert 1+2*K1/b0 < Q("1.001")
assert 577 < lo[1] < hi[1] < 580 and a[1] == 577
for j in range(1, 8):
    assert a[j]-(j == 1) > 4*j*138**j
rho = Q(138, 238)
assert 4*(8/(1-rho)+rho/(1-rho)**2) < 90
assert a[8] > 90*138**8
for j in range(1, 6):
    assert a[j]-(j == 1) > comb(5, j)*115**j
print("PASS all 33 parity envelopes, simple rational filters and asymptotic obstruction")


def W(m):
    return sum(Q(a[j], falling(m, j)) for j in range(34))


def S(k):
    return (Q("1.52")*Q(2, 5)**k+Q(1, 10*2**k)
            +(Q("1.96")+Q("44.44")*k+92*k*(k-1))/100**k)


def simple(m, c):
    return Q(m-c, m+c)**2


def fifth(m, c):
    return Q(m, m+c)**5


def tuned(m):
    return (1+S(m-227))/W(m)


def coarse(x, scale=10**14):
    lower = Q((x*scale)//1, scale)
    return lower, lower+Q(1, scale)


def root(x, scale=10**14):
    lower = Q(isqrt((x*scale**2)//1), scale)
    assert lower**2 <= x < (lower+Q(1, scale))**2
    return lower, lower+Q(1, scale)


def geometric2(n, pi, b):
    return ((2*pi*pi)**(n-1)*C/(b*factorial(n-2)*R**n))**2/n**3


def H(n):
    return root(geometric2(n, p, b1))[0], root(geometric2(n, q, b0))[1]


def M(n, pi, b, K):
    return 1+(2*K/b if n % 2 == 0 else 0)+sum(
        coeff(n, j, pi, b)/falling(n-2, j) for j in range(1, 34))


def V(n):
    l, u = H(n)
    return coarse(M(n, p, b1, K0)-u)[0], coarse(M(n, q, b0, K1)-l)[1]


def bracket(l, u, scale):
    low = (scale*l)//1
    assert low < scale*l <= scale*u < low+1
    return low


assert 2*q*q/(228*R) < Q(".43")
assert 238*H(240)[1] < 1
assert 2*q*q/((244-34)*R) < Q(1, 2)
assert H(244)[1]*(10*2**15+1) < W(242)
assert H(243)[0]*(10*2**14+1) > W(241)
assert S(15) < Q(".00002") and 242*S(15)/simple(242, 138) < 25
assert Q("1.001")*(1+S(15)) < Q("1.003")
print("PASS base and ratio data for the two infinite tails")
print("n, floor(10^5 v_n), floor(10^6 t_m |v_n|)")
for n in range(229, 244):
    m = n-2
    l, u = V(n)
    x, y = (-u, -l) if n == 229 else (l, u)
    assert x > 1
    assert simple(m, 108)*x > 1 and fifth(m, 115)*x > 1
    sharp = Q(1, 8) if n == 229 else simple(m, 138)
    assert sharp*x > 1
    if n == 229:
        assert simple(m, 109)*y < 1
    if n == 230:
        assert simple(m, 139)*y < 1
    if n == 233:
        assert 145357532000 < x*b0 < y*b1 < 145357533000
    t = tuned(m)
    assert 0 < t < sharp
    assert 1 < t*x <= t*y < Q("1.003")
    print(n, bracket(l, u, 10**5), bracket(t*x, t*y, 10**6))
print("PASS strict signs of the fixed comparison and all multiplier margins")


def budget(weight):
    # Sum 229..242. Starting at 243 use t <= 1 and H_{n+1}/H_n < 1/2.
    lower = upper = 0
    for n in range(229, 243):
        l, u = H(n)
        t = weight(n-2)
        lower += coarse(l*t)[0]**2
        upper += coarse(u*t)[1]**2
    upper += Q(4, 3)*H(243)[1]**2
    return root(lower)[0], root(upper)[1]


for name, weight, a0, a1 in (
        ("identity", lambda m: 1, ".02017", ".02018"),
        ("square108", lambda m: simple(m, 108), ".15953", ".15954"),
        ("fifth115", lambda m: fifth(m, 115), ".15638", ".15639"),
        ("corrected138", lambda m: Q(1, 8) if m == 227 else simple(m, 138),
         ".17377", ".17378"),
        ("tuned", tuned, ".17535", ".17536")):
    l, u = budget(weight)
    assert Q(a0) < 1/u <= 1/l < Q(a1)
    print("PASS geometric relative radius", name, a0, a1)
print("The physical distance is not evaluated by these comparisons.")
