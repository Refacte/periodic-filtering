"""Primal fixed-point charges, elementary lens and one-sided constants."""
from fractions import Fraction as Q
from math import comb, factorial
assert __debug__
M,J=21000,2450
den=10**36
def ceil(v):return -(-v.numerator//v.denominator)
def up(v):return ceil(den*v)
def step(u,v,s):
    a=(p*u+q*v+den-1)//den+s
    b=(c*u+d*v+den-1)//den+s
    assert a>=b>=0
    return a,b
A=B=0
X=Y=4*den
h=Q(6381510,10**12-6381510)
delta=Q("9.4e-6")
c=up(Q(".0035")+delta);d=up(Q(".023")+delta)
fee=up(Q("1.087"))
for j in range(M-1,J-1,-1):
    t=(j+32)*h
    b=1/((j-32)*(1-t/2-t*t/(6*(1-t/4))))
    assert 0<b<Q(".0205")**2
    p=up(1+Q("1.526")*b+delta)
    q=up(Q(".722")*b+delta)
    assert p>c and 2*den>p+q>c+d and 1+Q("1.526")*b+delta>1
    A,B=step(A,B,fee)
    X,Y=step(X,Y,0)
assert A<293938*den and X<143*den
print('PASS primal incoming terminal, rounded integer units 1e-36',A,X)
R,T,F=23900000000,11500000,4
assert 77000000*Q('3.38')+59120*Q('1.359')*294000+1<R
assert 59120*Q('1.359')*143+1<T
assert Q('.501')*10**11+R<10*R
assert Q('.995')<1 and Q('.14')*Q('.00724')/Q('.026')<Q('.04')
assert 2001*2*Q('1e-1178')+2*Q('1e-1190')<Q('5e-1175')
assert Q('.04')*Q('7e-1171')+Q('5e-1175')<Q('3e-1172')
assert R*Q('1.68e-1173')+T*Q('3e-1172')+F*Q('1e-1171')<Q('4.05e-1163')
print('PASS separate transfer, mixed price and terminal thresholds')
d=Q(1,2**78)
a=d/5;c=Q('.975')*d
r=d*d/8
assert (1-d*d/2)**2+c*c<1 and a*a+c*c<d*d
assert (1+r)**2-(1-d*d/4)**2<(Q('.867')*d)**2
assert Q(5,8)*(5+Q(2,3)*(1/Q('.975')+1/Q('.108')))<8
assert 2**13*20*d<Q(1,2**60) and 7+200*8//16==107
assert 2**166*(r-r**2/2)>127
assert 10**30*r<6*10**28
assert 2*108-2*127<-30 and 12*166+100<2**16
print('PASS harmonic barrier, endpoint multiplier and exponential reserve')
for m in range(249,560):
    k=m+1
    # Ratio of beta integrals after multiplication by the two indices.
    ratio=Q(k,k-2)*Q((k-13)*(k-14),(k-1)*k)
    z=Q(m-20,m+4)
    assert 0<z<ratio<1
    assert 1/(1-z*z)==Q((m+4)**2,48*(m-8))<k
    assert (m-12)*(m-13)*(m+4)-(m-20)*m*(m-1)==36*m+624
for p0 in (249,250,267,268):
    weights=[Q(m-20,m+4) for m in range(p0+2,p0+70,2)]
    for n in range(1,len(weights)+1):
        t=Q(1);v=Q()
        for r in reversed(weights[:n]):
            v+=(1-r*r)*t*t;t*=r
        assert v==1-t*t
print('PASS parity shifts, radial weights and finite equality examples')

# Information129. Compare slopes before multiplying by n*.
from math import factorial
d=Q(1,2**78)
cap=Q(7,4)
delta=d*d/8
assert (1-delta/2)*(cap+d)>cap+Q('.99')*d
assert 4*d*(cap-d)/delta>100
assert ((cap-d)/delta).denominator==1 and (4*d*(cap-d)/delta).denominator==1
assert (cap-d)*(1-8*d)>(1-10*d)*(cap+d)
assert 10**30*factorial(11)*2**11<10**31*11*4*10**9
# Exact stress test of the blind subspace. An exposed coefficient can
# be forced below zero while every specified reading and both jets vanish.
from math import comb
for M in range(1,15):
    # q distinct linear evaluations at real nodes 0, 2, 3, ..., q.
    for q0 in (1,2,5,9):
        p=[Q(1)]
        for r0 in [-1]*M+[1]*M+[0]+list(range(2,q0+1)):
            p=[-r0*p[0]]+[i-r0*j for i,j in zip(p,p[1:])]+[p[-1]]
        assert len(p)==1+q0+2*M
        for r0 in (-1,1):
            for j in range(M):
                assert sum(comb(i,j)*p[i]*r0**(i-j) for i in range(j,len(p)))==0
        assert all(sum(u*r0**i for i,u in enumerate(p))==0 for r0 in [0]+list(range(2,q0+1)))
        weights=[Q(5,4)**(272+i)*u for i,u in enumerate(p)]
        h=max(weights,key=abs)
        scaled=[-2*u/h for u in weights]
        assert min(scaled)==-2 and max(map(abs,scaled))==2
print("PASS information counts, disk and alias constants, 56 exact invisible perturbations")
