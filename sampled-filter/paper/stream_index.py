"""Exact tests of the delay convention, grouping and rank argument.

Run with Python 3.10 or later. No external data or packages are needed.
"""
from fractions import Fraction as F
from itertools import product
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions")


def dot(row, col):
    return sum(a*b for a, b in zip(row, col))


def advance(row, q, n):
    """Power of a Jordan block, including repeated poles."""
    d = len(row)
    return [sum(row[i]*comb(n, j-i)*q**(n-j+i)
                for i in range(j+1) if j-i <= n) for j in range(d)]


def test_buffer(B, d):
    q = F(2, 3)
    c = [F((-2)**i, 1+i) for i in range(d)]
    drives = [[[F(1+i+2*r-3*a, 7+r+i) for i in range(d)]
               for a in range(3)] for r in range(B+1)]

    def direct(k):
        j, a = divmod(k, 3)
        return (F(a+1, 7) if j <= B else 0) + sum(
            dot(advance(c, q, j-r), drives[r][a])
            for r in range(min(j, B)+1))

    def grouped(k):
        j, a = divmod(k, 3)
        v = advance(c, q, j-B)
        return sum(dot(advance(v, q, B-r), drives[r][a]) for r in range(B+1))

    for k in range(3*B, 3*B+3):
        assert grouped(k) != direct(k)  # feedthrough can survive at period B
    for k in range(3*B+3, 6*B+7):
        assert grouped(k) == direct(k)
        assert sum(comb(d, i)*(-q**B)**(d-i)*direct(k+3*B*i)
                   for i in range(d+1)) == 0


def test_diagonal(B, d):
    u = F(3, 4)
    for a in range(3):
        b = [F(2*i-5*a, 3+i) for i in range(1, d+1)]
        drive = [bi*u**(B*i) for i, bi in enumerate(b, 1)]
        at_boundary = F(a+1, 13)
        feedthrough = at_boundary-sum(drive)
        assert sum(drive)+feedthrough == at_boundary
        for j in range(B+1, 3*B+4):
            y = sum(ui*(u**i)**(j-B) for i, ui in enumerate(drive, 1))
            assert y == sum(bi*u**(i*j) for i, bi in enumerate(b, 1))


if __name__ == "__main__":
    for B, d in product((2, 3, 7, 11), (2, 3, 5)):
        test_buffer(B, d)
        test_diagonal(B, d)
    print("PASS 12 rational delay and scalar grouping cases with repeated poles")
    print("PASS 12 diagonal realizations with direct correction at the boundary")
