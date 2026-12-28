"""Checks for JacobiReview127.md. Only the standard library is used.

Moment arithmetic at finite nonsingular test parameters and rational checks
of each scalar allowance. The accompanying argument treats arbitrary degree,
the remote hypotheses and the actual Airy differential equations.
"""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("assertions must be enabled")

def inner(p, q, moments, shift=0):
    return sum(a*b*moments[i+j+shift] for i,a in enumerate(p) for j,b in enumerate(q))

def gram_schmidt(alpha, beta, size):
    # Divide the Jacobi weight by its mass. No differential equation
    # or Jacobi matrix is used to obtain the monic polynomials.
    mom=[Q(1)]
    for j in range(2*size+5):
        mom.append(mom[-1]*(beta+1+j)/(alpha+beta+2+j))
    basis=[]
    sq=[]
    for n in range(size+1):
        p=[Q(0)]*n+[Q(1)]
        for v, norm in zip(basis,sq):
            c=inner(p,v,mom)/norm
            for i,e in enumerate(v):
                p[i]-=c*e
        h=inner(p,p,mom)
        assert h>0 and all(inner(p,v,mom)==0 for v in basis)
        u=2*n+alpha+beta
        diag=(n+1)*(n+beta+1)/(u+2)-n*(n+beta)/u
        assert inner(p,p,mom,1)==h*diag
        if n:
            assert p[-2]==-n*(n+beta)/u
            assert h/sq[-1]==n*(n+beta)*(n+alpha)*(n+alpha+beta)/(u*u*(u*u-1))
            # Check strict variance. It would vanish if tp were treated as
            # a multiple of p in the original degree space.
            v1=inner(p,p,mom,1)
            v2=inner(p,p,mom,2)
            assert h*v2>v1*v1 and (v1-v2)/(h-v1)<v1/h
        for i in range(n):
            assert (i+1)*(i+beta+1)*p[i+1]+(n-i)*(n+i+alpha+beta+1)*p[i]==0
        # After clearing the denominator the identity is quadratic in t.
        k=2*n+alpha+beta+1
        b=1-alpha*alpha/k**2
        for t in (Q(1,7),Q(1,2),Q(5,6)):
            d=(beta+1)/t-(alpha+1)/(1-t)
            dp=-(beta+1)/t**2-(alpha+1)/(1-t)**2
            pot=dp/2+d*d/4-n*(n+alpha+beta+1)/(t*(1-t))
            assert 4*t*t*(1-t)**2*pot==k*k*t*(t-b)-(1-t+t*t)+beta**2*(1-t)
        basis.append(p)
        sq.append(h)

for beta in (0,1,2):
    for alpha in (Q(1,2),Q(3),Q(123,2),Q(10001,2)):
        gram_schmidt(alpha,beta,10)
print("PASS 132 exact monic polynomials, variance, recurrence and normal form for beta 0,1,2")

for N in range(3,105):
    lower=(N-1)%2
    upper=1 if N%2==0 else 2
    for beta in (lower,upper):
        d=(N-1-beta)//2
        assert N==2*d+1+beta and d>=0
        assert 2*(d+1)+beta+1==N+2
    assert upper>=1
for til in range(3,250):
    v=[min(i,til+1-i) for i in range(til+2)]
    assert 32*sum(x*x for x in v)>=til**3
    assert sum((x-y)**2 for x,y in zip(v,v[1:]))<=til+1
assert 4*Q(1,2000)+Q(8+32,10**6)<Q(1,80)
assert 8+Q(64,3)<40
print("PASS degree parity, atom-killing tests and finite window scalar bounds")

# Upper bounds at the largest proved width and the prior smaller width.
B=4*10**9*2*230**10
assert B>10**33 and factorial(14)*10**22<B
assert 350+15*138==2420
assert 5*10**138*1000*2<10**820
assert 2420-22+3*(3-820)==-53
assert 2420-22-820+2*(3-820)==-56
assert 526020+3*(3-180000)<-13000
assert 526020-180000+2*(3-180000)<-13000
assert 740000+10**8*Q(1,10**100)<10**6
# T>10^1020000. Use h<=10^-100 and log(2/h)<301 at h=10^-100.
assert 1000*2**235 < 10**100
assert Q(2,3)*301+301 < Q(10**100,5*2**235)
assert 2+Q(2,3)*5<8
assert Q(27,10)**5>96 and Q(27,10)**10>2000
assert (Q(3,8)-Q(1,100))*1000>300
assert (Q(49,100)-Q(1,100))*1900>300
print("PASS density derivative and degree-three weighted tail allowances")

# Bounds in units 1/alpha, taking alpha >= 100.
u=100
assert 2+Q(2,u)<3
assert (2*u+4+Q(1,4))*u<3*(u*u-1)
assert 3+2*(3+Q(1,u))<12
assert 2*12+10<100
assert Q(4,3)/Q('.49')+Q(12+2+8,10**6)<4
assert 3*Q(800,2500)==Q('.96')
print("PASS matrix perturbation, adjacent edge gap and Lipschitz cost")

# Explicit turning point and differential equation margins.
z=Q('.49')
assert 2*Q(1,2)**2/z**3<5
assert 6*Q(1,2)**2/z**4<27
assert 12/z**2<4**3
assert Q(1,2)*Q('.99')**2>Q(1,3)
assert 5/Q('.99')**2<6
assert 3*4+6*4**2<1000
assert 1+Q(3,2)<3
assert (Q(1,2)**4)*10**6>24*3
assert 1+1000*6 < 10**4
# e <= 2.75 by summing through degree 3 and bounding tail geometrically.
assert sum(Q(1,factorial(j)) for j in range(4))+Q(1,24)*Q(5,4)<Q(11,4)
assert Q(11,4)**49<10**22
assert 3*10**22<10**23
assert 10**22*(10**4+7*37000*10**23)<10**51
assert 10**80>2*10**51*10**22
assert 7*10**23*10**80*10**22<10**(2*100)
print("PASS Wronskian, slope, compact propagation and first-zero signs")

for h in [Q(1,100),Q(1,10**6),Q(1,10**100)]:
    L=1-1/(1+h)**2
    assert 4**3*(2+h)*(1+h)*h/(4*(1+h)**9)==16*L/(1+h)**6
    for m in [10**4,10**10+5]:
        alpha=Q(m-13,2)
        for N in [10,11]:
            assert N+alpha+2-(1+h)*alpha==N-m*h/2+2+13*h/2
assert 14*7**2+7*100<2000
assert 8/z <17 and 35/Q('.99') < 40
assert Q(35+2*40+2*17,3)<50
assert 5*4*50 < 2000
assert 4*10**80+2*2000<10**82
assert 82-340000 < -10001
assert 4/(1+Q(1,100))**3>3
print("PASS Airy coefficient, degree shift, uniform rounding allowance")

# Algebraic tests for the two-step shift. Include a mass at t=0.
for beta in (0,1):
    for A in [Q(0),Q(38),Q(10**30)]:
        x=[Q(0),Q(1,20),Q(1,8),Q(1,4)]
        w=[A,Q(2),Q(3),Q(1)]
        for c in (Q(0),Q(1,4),Q(1)):
            masses=[p*t**beta*(t-c)**2 for t,p in zip(x,w)]
            M=[sum(t**i*p for t,p in zip(x,masses)) for i in range(3)]
            assert M[0]*M[2]>M[1]**2
            assert (M[1]-M[2])/(M[0]-M[1])<M[1]/M[0]
assert Q(10,3)<4 and Q(5,3)<2
assert 2*Q('.011')+2*Q(1,100)<1
assert 4*Q(1,100)/Q('.9')**2<4
print("PASS endpoint mass, strict quotient shift and plateau margins")
