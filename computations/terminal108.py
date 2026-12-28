from fractions import Fraction as F
from math import factorial
r = F(19, 4)
U = [r**j / factorial(j+1) for j in range(48)]
b = [F(1)]
for n in range(1, 48):
    b.append(sum(((7*j-4*n)*U[j] - 2*r*U[j-1])*b[n-j]
                 for j in range(1, n+1)) / (4*n))
assert sum(map(abs, b[8:])) + 105*F(4, 5)**48 < F(1, 65)
for n in range(2, 8):
    c = b[:n]
    while len(c) > 1:
        assert abs(c[-1]) < abs(c[0])
        c = [c[0]*x - c[-1]*y for x, y in zip(c[:-1], c[:0:-1])]
    assert c[0]
print('PASS rational Schur tests n=2..7, uniform tail n>=8')
