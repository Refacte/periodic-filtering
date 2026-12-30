"""Exact checks for the six-cell exclusion and its normalized examples."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def root(q):
    assert q >= 0
    m = 10**16
    t = isqrt(q.numerator*m*m//q.denominator)
    r=Q(t+1,m)
    assert (r-Q(1,m))**2 <= q < r*r
    return r

def expneg(x):
    # exp(-x) < 1/(sum_{n=0}^100 x^n/n!)
    assert x>0
    t = v = Q(1)
    for i in range(1,101):
        t *= x/i
        v += t
    return 1/v

def h(z):
    return 2*z-z*z

# Universal .312 bound and stronger .265 bound.
e,f,g,u=map(Q,(".265",".204",".312",".322"))
assert h(e)+h(Q(".7"))>1
assert h(g)>(1-g)/(1+g)
assert h(e)+f*f>(1-f-e)/(1-f+e)
assert (1-u)**2<h(e)
for x in (0,u):
    r=1-root(x*x+h(f)+Q('.0017')+g*g)
    assert Q('.99')*r*(1-g)>f*(1-x)
print("PASS terminal lengths")

def check(E,A,D,c,eps,claim):
    D,c,eps,claim=map(Q,(D,c,eps,claim))
    assert 0<D<Q('.0017') and 0<c and 0<eps<E
    A,E=Q(A),Q(E)
    assert (1+E*Q('.9'))*expneg(E*Q('.9')) < Q('.005')
    R=1+A*expneg(E)/E**2
    P=1+A*expneg(2*E)
    m=1-4*eps
    assert (1-6*eps)>Q('.99')*P
    delta=(R+P/4+c)*E**2/(A*Q('.995'))
    assert 0<delta<Q('.1')
    alpha=root(D+2*delta)
    b=root(h(alpha)+2*D)
    y=alpha/(1+alpha)*(R+c-(1-alpha)*m/2)
    hi=b*(P+2*y/(1-b))
    lo=m*(1-e)*(1-root(h(b)+2*D+e*e))
    assert 0<alpha<1 and 0<b<Q('.25') and 0<hi<lo-Q('.0016')
    gap=c*D/(1/eps+A/E)
    assert gap>=claim
    if E==25:
        assert 1/eps==A/E
    print(f"PASS rate {E}, width {D}, charge {c}, normalized > {claim}")
    print("  upper %.10f  lower %.10f  margin %.10f"%(hi,lo,lo-hi))

check(12,4000000,'.0003','1.4','.001','1.25e-9')
check(13,6000000,'.0004','.95','.001','8e-10')
check(14,12000000,'.0005','.5','.001','2.9e-10')
check(25,2500000000,'.0006','.05','1e-8','1.5e-13')
check(40,1000000000000,'.0006','.02','.001','4.7e-16')

# Limit for prescribed pole masses.
D,c=Q('.0006'),Q('.05')
alpha=root(D)
b=root(h(alpha)+2*D)
y=alpha/(1+alpha)*(1+c-(1-alpha)/2)
hi=b*(1+2*y/(1-b))
lo=(1-e)*(1-root(h(b)+2*D+e*e))
assert 0<alpha<1 and 0<b<Q('.25') and 0<hi<lo-Q('.0016')
assert lo-hi>Q('.002')
print("PASS limiting fixed masses, margin %.10f"%(lo-hi))
