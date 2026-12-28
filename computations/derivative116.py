"""Derivative energy margin with the eleven exact endpoint terms of Theorem 144.

Run with assertions, from the edition directory. Bounds on the jets
and on K,L are analytic inputs. No physical sample or energy is used.
"""
from fractions import Fraction as Q
from math import factorial, prod, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

# pi = 8 atan(1/3) + 4 atan(1/7) by the tangent addition formula.
def angle(m, terms):
    return sum(Q((-1)**i, (2*i+1)*m**(2*i+1)) for i in range(terms))
p=Q("3.14159265358979323846")
q=p+Q(1,10**20)
assert p<8*angle(3,24)+4*angle(7,24)
assert q>8*angle(3,25)+4*angle(7,25)
K0,K1=Q("241.725"),Q("241.726")
b0,b1=Q("4503064022.213")-K1,Q("4503064022.215")-K0
eps=Q(1,10**7)
R=Q(".202895118378028313")
C0,C1=Q(".0485"),Q(".056")
data=[s.split()[1:] for s in Path("diag114-34.txt").read_text().splitlines()
      if s.startswith("amplitudes ")]
assert [int(row[0]) for row in data]==list(range(34))
def coeff(n,j):
    _,l,r=data[j]
    h=(-1)**(j+1)*Q(l)+(-1)**(n+1)*Q(r)
    assert h>0
    return ((2*p*p)**j*h*(1-eps)/(q*b1),
            (2*q*q)**j*h*(1+eps)/(p*b0))

def endpoint(n):
    m=n-2
    v,w=(Q(1),Q(1)) if n%2 else (1+2*K0/b1,1+2*K1/b0)
    for j in range(1,11):
        l,u=coeff(n,j)
        d=prod(range(m-j+1,m+1))
        v+=l/d
        w+=u/d
    return v,w

def sqrt_pair(n):
    scale=10**20
    i=isqrt(n*scale**2)
    return Q(i,scale),Q(i+1,scale)

def geo(n):
    lo,hi=sqrt_pair(n)
    m=n-2
    d=factorial(m)*R**n*n
    return (2*p*p)**(n-1)/(b1*d*hi),(2*q*q)**(n-1)/(b0*d*lo)

def factor(n):
    return Q((n-2)*(n-3)*(n-4),227*226)

def interval(x,y,places):
    k=10**places
    l=(x*k)//1
    u=(y*k)//1+1
    assert 0<l<k*x<=k*y<u
    def fmt(a):return f"{a//k}.{a%k:0{places}d}"
    return fmt(l),fmt(u)

# Infinite part. Dominate the scaled geometric term and use a convex minorant.
for n in (230,231):
    for j,cut in enumerate((0,577,206000,56*10**6,13*10**9)):
        if j: assert coeff(n,j)[0]>cut
assert 238*C1*geo(240)[1]<1
assert 2*q*q/(238*R)<Q(1,2)
alpha=[Q(1)]+[min(coeff(n,j)[0] for n in (230,231)) for j in range(1,11)]
def envelope(m,loss):
    value=m*(m-1)*(m-2)+(alpha[1]-loss)*(m-1)*(m-2)+alpha[2]*(m-2)+alpha[3]
    for j in range(4,11):
        value+=alpha[j]/prod(range(m-j+1,m-2))
    return value/(227*226)
for m in range(238,268):
    assert envelope(m,1)>6200
for n in range(232,240):
    assert factor(n)*(endpoint(n)[0]-C1*geo(n)[1])>6200
def E(m):
    return envelope(m,Q(1,2**30))
assert E(307)>Q("6127.85") and E(309)>Q("6127.85")
assert Q("6127.716")<E(308)<factor(310)*endpoint(310)[1]<Q("6127.72")
print("PASS least energy margin among n>=232 occurs at n=310, (6127.716,6127.72)")
def third(C):
    return (factor(231)*(endpoint(231)[0]-C*geo(231)[1]),
            factor(231)*(endpoint(231)[1]-C*geo(231)[0]))
assert 5544<third(C1)[0]<third(C0)[1]<5832
assert Q("5831.315")<third(C0)[0]
print("PASS margin at n=231 in (5544,5832) throughout, baseline >5831.315")
u,v=endpoint(229)
x,y=endpoint(230)
a,b=geo(229)
c,d=geo(230)
assert factor(229)==225
t=factor(230)/225
assert t==Q(228,225)
assert C0*a>v and x>C1*d
Cl=(u+t*x)/(b+t*d)
Cu=(v+t*y)/(a+t*c)
assert C0<Cl<Cu<C1
ML=225*t*(a*x-d*v)/(b+t*d)
MU=225*t*(b*y-c*u)/(a+t*c)
assert ML>0
assert Q("0.0522038993")<Cl and Cu<Q("0.0522039095")
assert Q("3072.2886")<ML and MU<Q("3072.2902")
print("Cstar", *interval(Cl,Cu,10))
print("Mstar", *interval(ML,MU,4))
def margins(C):
    assert C0<=C<=C1
    return (225*(C*a-v),225*(C*b-u)),(225*t*(x-C*d),225*t*(y-C*c))
def budget(C):
    a,b=margins(C)
    return min(a[0],b[0]),min(a[1],b[1])
for C in (C0,C1):
    assert max(pair[1] for pair in margins(C))<5544
assert Q("2300.8854")<margins(C0)[0][0]<margins(C0)[0][1]<Q("2300.8870")
assert Q("3403.6627")<margins(C0)[1][0]<margins(C0)[1][1]<Q("3403.6643")
fixed=Q(".0522039044")
assert Q("3072.2886")<budget(fixed)[0]
print("fixed .0522039044",*interval(*budget(fixed),4))
print("baseline",*interval(*budget(C0),4))
print("baseline other",*interval(*margins(C0)[1],4))
print("top",*interval(*budget(C1),4))
# Z_n = a_n s_n g_n. Bound the omitted squared norm after n=244 by ratio 1/2.
assert 2*q*q/(R*225)<Q(1,2)
z0=z1=0
for n in range(229,245):
    f,g=geo(n)
    z0+=(factor(n)*f)**2
    z1+=(factor(n)*g)**2
z1+=Q(4,3)*(factor(245)*geo(245)[1])**2
assert Q("230580.0537")**2<z0<=z1<Q("230580.0538")**2
print("PASS derivative norm of amplitude direction in (230580.0537,230580.0538)")
print("No physical derivative energy or physical sample is enclosed.")

