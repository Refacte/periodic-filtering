"""Arithmetic for TiltReview128.md. Requires the cited remote and collar bounds."""
from flint import arb as B, ctx
if not __debug__:
    raise RuntimeError("Assertions required")
ctx.prec=512
H=B("1e-100")
a1=B("5340.94790",".000005")
a2=B("734712.460",".001")
a3=B("9.87141e7","56")
W0=a1/2
c=a2/(2*a1)
g=(a3+3*a2)/(4*a1)-c*(c+1)
k=-3*g/2
assert B("68.78109") < c < B("68.78110")
assert -76<g<-75
assert B("113.72")<k<B("113.74")
print("PASS c, normalized curvature, quadratic shift", c.str(10),g.str(10),k.str(10))
assert 2*10**97*H < B(".003")
assert 1000*H < B(2)**-167
assert 1/(2*(1-24*H)**B("1.5"))<B(".501")
assert 3/(4*(1-24*H)**B("2.5"))<1
# E=W'-P_W', Cauchy on the u radius from Schwarz's quadratic bound.
res=B(".376")*2**334
assert res < B("1.32e100")
assert B(".501")*24 < 13
v=res*13*B(".501")**2/a1
assert v<B("8.2e96")
assert res*13*H<20
print("PASS curvature transfer cost per h",v.str(9))
# Crude smooth-term costs on 0 <= t <= 24 h.
assert (B("1.01e8")*B(".501")**2+10**6)/a1 < 5100
assert B("1.01e8")*24*2 < 10**10
assert 24*72**3*B("1.2")+3*10**10+6*72*24*5100+2*120*110 < 10**12
assert B("8.2e96")+10**12 < B("1e97")
assert 120*24+77*24**2/2 < 10**6
# Cut at t=24h. In coefficient normalization, tails cost < exp(-10T).
assert B(".51")*B(24).log()-B(".499")*24 < -10
assert B(".51")/24 < B(".499")
assert 1+1+B(".51")*B(96).log() < 8
# Airy scale and diagonal
assert B(2)**100>10**30
assert 2*10**6/(1-10**6*H**2) + 10 < 4*10**6
# j=d+1. Compare D_beta(j+1)-D_beta(j) with (2j+1+beta)/alpha.
assert B(".28")/B(".499")<1
assert (6+4)*B(".28")**2/B(".499")**2 < 5
assert 160+5+2 < 200
# Quotient secant bound in units h^2.
assert 76*10**7/2 + B("1.51e97")+1 < B("2e97")
assert B("113.72")-2*10**97*H > 113
assert B("113.74")+2*10**97*H < 114
assert 2*3*10**97*H**2 < B(".001")
assert B(".5")-B(".00001")-H > B(".49")
assert B(".5")+B(".00001")+H*3 < B(".51")
print("PASS comparison, cutoff, secant and separation margins")
print("PASS maximum half-width divided by h squared", (3*10**97*H).str(6))
