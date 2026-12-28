"""Independent arithmetic for CollarReview129.md. Run python -B collartest129.py.
Uses input boxes and previously established analytic comparisons. No trajectories.
"""
from fractions import Fraction as Q
from math import factorial as fact
from flint import arb as B, ctx

if not __debug__:
    raise RuntimeError("enable assertions")
ctx.prec = 384
two = B(2)
ten = B(10)
# Exact coefficients of E_{k+1} at (-x)^l, omitting (-x)^k(c_0-log x)/k!
# with c_0=(E1+log)(0) defined after log removal. Check the k recursion.
def part(k, l):
    if k == l:
        return sum((Q(1,i) for i in range(1,k+1)),Q(0))/fact(k)
    return Q(1,(k-l)*fact(l))
for k in range(1,65):
    for l in range(71):
        assert k*part(k,l)==Q(1,fact(l))+(part(k-1,l-1) if l else 0)
print("PASS E moments, recurrence k=1..64 on regular coefficients through 70")
a=two*B.pi()**2
d=two**-78
delta=d*d/8
eps0=d*d/4
r=two**-18
c=two**-12
p=two**-24
fa=3*two**-57
fy=3*two**-75
df=7*two**-76
tau=11*a*d/10
assert 0<two**-55-fa-2*two**-100
assert 0<two**-73-df-2*two**-100
assert all(rate>fy+2*two**-100 for rate in (df,a*p/2,c/4-a*p))
assert tau+two**-77 < min(fy,fa*r)
assert tau < c/2-a*p and 2**13*a*d < fa/2
assert 10*B(70).exp()*(B(260).exp()+4/fa) < B(350).exp()
assert delta==two**-159 and 2**169*delta/4==256
assert (1+delta)**2+1-d*d < 2*(1-eps0)
assert (1-d*d/2)**2+(d*19/20)**2 < 1
assert 2**200*eps0 > 1000
assert B.pi()*3/8>1
assert 1/(2*(1+delta))-4*B(".0001")-B(".01")>B(".25")
print("PASS rates, gluing, log sum, tau",tau.str(10),"cut allowance limit at floor", (B("4.5e9")*delta).str(10))
# Avoid materializing P, S. P > 2^4096. Entries count powers of P.
S=30000
n=117020
assert 1500*n==5851*S
assert 5*S//2 + 10 - 78000 <= -2990  # central mesh
assert 78000+101 < 78300 and 78300-87000 < -6000
assert 78300+2*300+3 < 3*S
assert 1+S-n < -87000  # seed split and directional seed
assert 10-n < -117000
assert 1+2*S-n < -57000  # matching disks
assert 3+3*S//2-57000 < -22
assert n-1>3*S and 4*S-1>n and n+1<4*S
assert 2**74==4*2**72
assert (1+2*B.pi())*ten**19 < ten**20
assert all(ten**(20+5*j)*20**j/(B.pi()*fact(j))<ten**40 for j in range(4))
assert 32*B(351).exp()*2**13*a+64/delta**2<two**4096
print("PASS exponent ledger, n* = P^117020, Y = 2^74 n*")
for val in (two**-15,7*two**-200):
    assert 20*val+B(".0001")<B(1)/20
# Core error estimates involving the 16th slot.
def raw():
    return 250*56*B(56).sqrt()*3000*(B(135)/264)**222
assert raw()<B("6.85e-57")
assert 100*6*raw()/B(".48") < ten**-53
h15=(56*B.pi()).exp()*(ten**-53+ten**-99*2**15/(1-two**-82))*ten**75
assert h15<B("2.542e98")
assert (1+2*B.pi())*ten**12*h15+ten**95<ten**113
M=ten**7*2**102
assert ten**13*2**102 < ten**44
assert ten**35*ten**B("17.5")*ten**-1100*2 < ten**-1040
assert ten**35*M**3*ten**-3500 < ten**-3350
assert ten**35*M**3*ten**-4000 < ten**-3850
assert 10**300*(ten**-1040+ten**-3350) < ten**-700
assert 10**300*ten**-3850*B(1).exp()/(1-B(1).exp()*ten**-5) < ten**-3500
print("PASS order 15 and uniform amplitude prices",raw().str(9),h15.str(9))
def amplitude(j):
    if j==15:
        return ten**113
    if j<=20:
        return ten**(60+6*j)
    if j<=29:
        return ten**(98+13*j)
    return ten**(301+13*j)+ten**(-700+44*j)+ten**(-3500+44*j)*fact(j)
def contribution(b,order,j,x):
    k=j-b
    z=amplitude(j)*2*20**j/fact(j-1)
    if b==12:
        z*=B(fact(j-1))/fact(j-12)/ten**33
    return z*(fact(k)//fact(k-order))*x**(k-order)
for power,limits in [
        (167,("7e-80","5e-29","3e22","2e-52",".094")),
        (159,("3e-70","8e-22","2e27","3e-45","6200"))]:
    x=two**-power
    assert 20*ten**44*x*31/18 < B(".5")
    for (base,order),limit in zip([(11,0),(11,1),(11,2),(12,0),(12,1)],limits):
        vals=[contribution(base,order,j,x) for j in range(15,31)]
        err=sum(vals)+vals[-1]
        assert err<B(limit)
        print("PASS radius 2^-%d"%power, "q" if base==11 else "W",order,err.str(9))
# Rebuild the Jacobi shift via normalised derivatives of the two factors.
v1=B("5340.94790",".000005")
v2=B("734712.460",".001")
v3=B("9.87141e7","56")
C=v2/(2*v1)
G=(v3+3*v2)/(4*v1)-2*C*C+C*(C-1)
K=-3*G/2
assert B("68.78109") < C < B("68.78110")
assert B("113.72") < K < B("113.74")
assert B(".376")*2**334*13*B(".501")**2/v1+10**12 < ten**97
assert 2*ten**97*ten**-100<B(".003")
assert 4*ten**6*ten**-100<B(".001")
assert B(".51")*B(24).log()-B(".499")*24<-10
print("PASS Jacobi tilt and cutoff",C.str(10),G.str(10),K.str(10))

# Half disk. Distance h is d^2-|v|^2. Worst ratio occurs at smallest h.
a0=d*(1-d)
assert (1-3*d*d/8)**2+a0*a0 < (1+delta)**2
assert 2*delta+delta**2+d*d/2<B('.751')*d*d
h=B('.249')*d*d
assert h>3*d**3
assert (h+d**4/64)/(h-3*d**3)<B('1.001')
assert 2/B.pi()*B('1.001')<B('.64')
assert Q('.015')+43*Q('.64')/16==Q('1.735')
assert (1+delta).log()*2**160>B('1.99')
assert -(1-2*delta).log()<3*delta
assert 1+S-n==-87019 and 10-n==-117010
assert 57344*(1+2**200)*8 < 2**(4096*19)
assert 2**(157-78)==32*2**74
print("PASS diameter, exposed arc, angular estimate, sign threshold and comparison range")
