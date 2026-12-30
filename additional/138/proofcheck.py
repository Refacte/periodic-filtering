"""Exact checks for the velocity estimate and the two finite Hankel formulas.
Use Python 3.10+ with assertions enabled. No external libraries are needed.
"""
from fractions import Fraction as F
from math import prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def guard(delta, near, width):
    # near is minimum z-to-probe distance divided by d.
    # width is the radius (in d units) of each possible negative strip.
    assert 5-3 > 0 and 4*delta < 1  # 4 sqrt(delta) < 2
    assert 2*3*64 == 384
    assert 2*384*4*delta < 1
    assert 2*(96+32+1536) == 3328 < 4000
    assert F(1,2)-2000*delta >= near
    assert 64*delta+(1536*delta)**2 < width**2/4
    assert near-F(1,50)-(1536+1600)*delta > F(1,3)
    delay=near-F(1,50)-width
    assert delay >= F(2,5) and delay >= 4*width
    # For s >= delay, s²/2 - 4 width (s-delay) increases from delay²/2.
    if width==F(1,100):assert delay>8*width

for d in [F(1,10**12),F(1,10**7),F(3,10**7)]:
    guard(d,F(49,100),F(1,100))
guard(F(1,10**5),F(48,100),F(6,100))
assert F(9,10)*F(3,5)-F(2,5)>F(1,16)
assert 1-F(3,5)**2 > F(1,2)
a=F(1,16)
assert 5*a/4+(a+a*a)/4==F(97,1024)
assert 22*F(1,100)<F(1,2)
print('PASS velocity and weighted-absorption arithmetic')

def check(R,H):
    # H is the proposed unsigned entrywise inverse.
    m=len(R)
    M=range(m)
    s=[(-1)**i for i in M]
    A=[[(-1)**(i+j+m)*H[i][j] for j in M] for i in M]
    assert all(all(x>=0 for x in row) for row in H)
    assert all(sum(R[i][k]*A[k][j] for k in M)==(i==j)
               for i in M for j in M)
    v=[sum(A[i][j]*s[j] for j in M) for i in M]
    t=sum(s[i]*v[i] for i in M)
    assert abs(t)==sum(map(sum,H))
    assert all(4*abs(v[i])<abs(v[i+1]) for i in range(m-1))
    assert all(sum((R[i][j]-s[i]*s[j]/t)*v[j] for j in M)==0 for i in M)
    return 1/abs(t)

def periodic(d,q,r):
    # Exact rational test inputs varying the parameters q=e^-1 and r.
    m=d+1
    M=range(m)
    z=1/q
    X=q**(d+2)/r
    tau=X*r
    C=F(7,240)/(1+2*tau)
    T=(r*z*z-z)/(1-r)
    assert r*z>1 and T>4
    R=[[-C*(x:=X*z**(d-i-j))*max(x-tau,0) for j in M] for i in M]
    def b(k):
        if k<0:return F(0)
        return sum(c*T**(k-p) for p,c in enumerate([1,z+z*z,z**3]) if k>=p)/(C*X*X*(1-r))
    H=[[b(i+j-d) for j in M] for i in M]
    return check(R,H)

def integer(d,q,x):
    m=d+3
    M=range(m)
    y=[q**i for i in M]
    R=[[-(t:=x*y[i]*y[j])**3/(768*(1+2*t)) for j in M] for i in M]
    ds=[prod(abs(y[i]-y[j]) for j in M if j!=i) for i in M]
    p=[prod(1+2*x*y[i]*y[j] for j in M) for i in M]
    H=[[768*p[i]*p[j]/(x**3*(2*x)**(m-1)*y[i]**3*y[j]**3
                        *ds[i]*ds[j]*(1+2*x*y[i]*y[j])) for j in M] for i in M]
    return check(R,H)

for d in range(2,9):
    q=F(10,27)
    a,b,c=(periodic(d,q,F(t,100)) for t in [61,68,77])
    assert a>b>c>0
    a,b,c=(integer(d,q,F(t,100)) for t in [14,20,36])
    assert 0<a<b<c
print('PASS 42 rational matrix inverse formulas, perturbations, stability and monotonicity spot checks')
