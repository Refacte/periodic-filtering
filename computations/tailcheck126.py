"""Arithmetic and structural tests for TailReview126.md and Edge126.tex.
No reconstructed trajectories. Analytic continuation and asymptotic passage
are arguments in the paper. This checker imports no other project module."""
from fractions import Fraction as Q
from math import prod,factorial,comb
if not __debug__: raise RuntimeError("enable assertions")
def ff(n,k):
    return prod(n-i for i in range(k))
c=Q(1,2**12)
r=Q(1,2**18)
delta=Q(1,2**235)
nu=Q(1,2**90)
tau=40*Q(1,2**116)
s=2**1024 # small lower bound on S and on P
assert 6*tau < nu*r
assert tau < min(nu/2,c/2-20*Q(1,2**24))
assert 100*Q(1,2**15)<Q(1,100)
assert 2**13*20*2*delta<nu/2
assert 16*2*2*c*4<s and 2-9+5==-2
assert 2**72*4<s**3 and 2**54*2<s
assert 56*2*8<s and 4-10+5==-1
assert 2**245*delta/4==256 and (2**245-1)*delta/4>255
assert Q(202,1020)+Q(1,4)<Q(1,2)
assert 10*(1+Q(4,nu)/2**260)<2**20 # bound in units e^330
print("PASS earlier indices, telescope, directional split and delayed outer budget")
# For log at sign e, coeff of k after subtracting through j-1.
# log(1-x) has right-bank jump -2pi*i. At the opposite end the
# change of variable restores that convention, contributing e^k.
for e in [-1,1]:
    for k in [16,17,250,251]:
        m=k-1
        for j in [11,12,13,14]:
            raw=sum((-1)**i*comb(j,i)*Q(-e**k,k-i) for i in range(j+1))
            assert raw==(-1)**(j+1)*e**k*Q(factorial(j),ff(k,j+1))
            qs=-(-1)**j*e**k*j
            norm=k*ff(m,11)*raw
            assert norm==Q(factorial(j-1)*qs,ff(m-11,j-11))
            assert Q(ff(j,12),j)==(0 if j==11 else Q(factorial(j-1),factorial(j-12)))
assert 350+15*35003<526000 and 2*factorial(14)<10**20
assert 526020+3*(3-180000)<-13000
assert 526020+2*(3-180000)-180000<-13000
assert 526020-300000*2<0
assert Q(3,8)+Q(1,16)*2==Q(1,2)
for n in [1000,1001,2000,10**12]:
    price=10**6*(Q(4,ff(n-11,3))+Q(6,ff(n-11,4)))
    assert price*n**3+1<9*10**7
    assert Q(n*n,(n-11)*(n-13))-1<=Q(26,n)
print("PASS signed raw logarithms by exact finite differences, W and beta charges")
assert Q(1,50)+Q(1,100)+Q(9,1000)<Q(1,20)
assert Q(3,8)-Q(1,1000)>Q(1,3)
assert 2*180000*3*2**235*30<10**180000
for d in range(1,48):
    assert Q((8*(d+1))**d,factorial(d))<=48**d
    assert Q(1)+Q(2,3)*5+1<8
assert Q(27,10)**5>96 and Q(27,10)**10>2000
assert 2**13*20*2*delta<nu/2
assert Q(3,8)-Q('.01')>Q(300,1000) and Q('.48')*1900>300
assert Q(1,100)*8<Q(1,10)
print("PASS interpolation and rescaled square estimates")
def inner(p,q,a):
    # Integral over t via beta recurrence, independent of the monic recursion.
    moments=[1/(a+1)]
    for j in range(1,len(p)+len(q)):
        moments.append(moments[-1]*j/(a+1+j))
    return sum(x*y*moments[i+j] for i,x in enumerate(p) for j,y in enumerate(q))
def basis(n,a):
    # Construct monic coefficients by the differential equation.
    p=[Q(0)]*n+[Q(1)]
    for j in range(n-1,-1,-1):
        p[j]=-p[j+1]*(j+1)**2/((n-j)*(n+j+a+1))
    return p
for a in (Q(1,2),Q(3),Q(17,2),Q(10001,2)):
    for n in range(1,10):
        p=basis(n,a)
        pn=inner(p,p,a)
        assert all(inner(p,[0]*i+[1],a)==0 for i in range(n))
        diag=inner([0]+p,p,a)/pn
        assert diag==(n+1)**2/(2*n+2+a)-n*n/(2*n+a)
        v=n*(n+a)/(2*n+a)**2
        prev=basis(n-1,a)
        assert pn/inner(prev,prev,a)==v*v/(1-1/(2*n+a)**2)
        # A monic Jacobi polynomial under the change to normal form.
        # Test the numerator identity at a unisolvent grid in t.
        k=2*n+a+1
        b=1-(a/k)**2
        for t in [Q(1,4),Q(1,2),Q(3,4)]:
            lp=1/t-(a+1)/(1-t)
            dp=-1/t**2-(a+1)/(1-t)**2
            out=dp/2+lp**2/4-n*(n+a+1)/(t*(1-t))
            assert out*4*t**2*(1-t)**2==k*k*t*(t-b)-(1-t+t*t)
# Companion even-truncation form, one extra t factor.
for a in (Q(1,2),Q(3),Q(17,2),Q(10001,2)):
    prev=[Q(1)]
    for n in range(1,10):
        p=[Q(0)]*n+[Q(1)]
        for j in range(n-1,-1,-1):
            p[j]=-p[j+1]*(j+1)*(j+2)/((n-j)*(n+j+a+2))
        pn=inner([0]+p,p,a)
        assert all(inner([0]+p,[0]*i+[1],a)==0 for i in range(n))
        diag=inner([0,0]+p,p,a)/pn
        assert diag==(n+1)*(n+2)/(2*n+3+a)-n*(n+1)/(2*n+a+1)
        u=2*n+1+a
        assert pn/inner([0]+prev,prev,a)==n*(n+1)*(n+a)*(n+a+1)/(u*u*(u*u-1))
        prev=p
        k=2*n+a+2
        b=1-(a/k)**2
        for t in [Q(1,4),Q(1,2),Q(3,4)]:
            lp=2/t-(a+1)/(1-t)
            dp=-2/t**2-(a+1)/(1-t)**2
            out=dp/2+lp**2/4-n*(n+a+2)/(t*(1-t))
            assert out*4*t**2*(1-t)**2==k*k*t*(t-b)-(1-t+t*t)+1-t
assert 2440+3*(3-820)==-11 and 2440+2*(3-820)-820==-14
assert Q(8,2500)*Q(1,10**13)<Q(4,10**16)
print("PASS Jacobi matrix and differential normal form by exact beta arithmetic")
# Bounds scaled by 1/alpha. sigma >= 10^6, h<=1e-9.
q=10**6
assert 1+Q(6,10**9)<Q(11,10) and Q(4,1)/Q(11,10)**3>1
assert Q(1,5)-Q(2,q*q)>Q(1,6)
assert Q(1,6)*Q(10,11)**2>Q(1,20)
assert 4*(Q(1,2000)+Q(2,q))+Q(32,q)<Q(1,80)
assert 8+Q(64,3)<40 and 100-Q(31,q)>40
for l in range(3,257):
    vec=[min(i,l+1-i) for i in range(l+2)]
    norm=sum(x*x for x in vec)
    assert norm*32>=l**3
    assert sum((b-a)**2 for a,b in zip(vec,vec[1:]))<=l+1
# Cubing the correction relation at positive sample h. Algebra exact.
for h in [Q(1,10),Q(1,1000),Q(1,10**9)]:
    L=1-1/(1+h)**2
    assert (4/(1+h)**3)**3*h*(2+h)*(1+h)/4==16*L/(1+h)**6
print("PASS discrete gradient and triangular trial costs, Airy scaling factor")
