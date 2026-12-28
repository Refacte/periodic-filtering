"""Sharp outer-radius test for the exact eleven-term comparison.
Run from the edition directory. Importing derivative116 replays its checks.
"""
from derivative116 import Q, b0, b1, C0, margins, geo, endpoint, envelope, factor
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")

r=Q("1.00368728")
R=Q("1.00368729")
h0,h1=[x/225 for x in margins(C0)[0]]
assert 46048*10**6<h0*b0<h1*b1<46050*10**6
def scaled(m,loss,rho):
    return envelope(m,loss)*rho**(m-227)/factor(m+2)

for m in range(228,238):
    n=m+2
    assert r**(m-227)*(endpoint(n)[0]-C0*geo(n)[1])>h1
for m in range(238,268):
    assert scaled(m,1,r)>h1
# Positive reciprocal-product sum times a geometric sequence is log-convex.
def F(m):
    return scaled(m,Q(1,2**30),r)
assert min(F(461),F(463))>h1
assert F(462)<endpoint(464)[1]*r**235<h0
assert scaled(462,Q(1,2**30),R)>h1
print("PASS critical radius in (1.00368728,1.00368729), active competitor m=462")
print("PASS first absolute scaled margin in (46048,46050) million")
# Junction counterexample to the weak trace-only reading at rho=1.10.
assert Q("1.10")**227<5*10**19
assert sum(Q(29**j,factorial(j)) for j in range(31))>46050*10**6
print("PASS weak boundary-trace counterexample, radius 1.10")
print("No physical outer-circle value or jump integral is estimated.")

