"""Exact rational comparison for the inputs of QuarticRows.lean.

Run in Notes beside phasepoly.py. This is independent of the Lean proof.
"""
from fractions import Fraction as Q
from math import comb, factorial
from phasepoly import U

if not __debug__:
    raise RuntimeError("enable Python assertions")

d = Q(253, 1000)
cut = Q(1, 10**12)
cap = [
    ["0.0000000050714","0.00000012057","0.0000027566","0.000060512","0.00127351"],
    ["0.00000003905","0.00000084637","0.000017597","0.00035047"],
    ["0.00000017275","0.000003352","0.000062121"],
    ["0.00000044528","0.0000076435"]
]
A = B = cut
D = [[cut for x in row] for row in cap]
for j in range(33):
    for i in range(65-2*j):
        a = abs(U(i,j,20))
        if not a:
            continue
        assert i + 2*j >= 22
        if j < 4:
            for k in range(5-j):
                D[j][k] += a * comb(i,k) * factorial(k) * d**(i+2*j-10)
        elif i >= 2:
            A += a * d**(i-2) / 10**(j-4)
        else:
            assert j >= 11
            B += a * d**i / 10**(j-5)
for j in range(4):
    for k in range(5-j):
        assert D[j][k] < Q(cap[j][k]), (j,k)
assert A < Q("0.0000086")
assert B < Q("0.000000004")
print("PASS QuarticRows inputs from triangular coefficients through weight 64")
