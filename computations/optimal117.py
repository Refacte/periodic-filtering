"""Integer-interval check of optimal circles for full and tail-only budgets.
Usage: python -B optimal117.py in the edition directory. Standard library only.
Inputs are the analytic interval certificates printed by multi115, endpoint111.
No interval library, floating point or physical sample is used in the proof.
"""
from fractions import Fraction as F
from math import isqrt,factorial,prod
from pathlib import Path
import re
if not __debug__: raise RuntimeError("enable assertions")
U=10**35
N=2048
D=226*227
B=224381
def ceil(x,y):return -((-x)//y)
def floorf(x):return x.numerator*U//x.denominator
def ceilf(x):return ceil(x.numerator*U,x.denominator)
def scaled(x):
    z=F(x)*U
    assert z.denominator==1
    return z.numerator
def decimal(x):
    return ('-' if x<0 else '')+str(abs(x)//U)+'.'+('%035d'%(abs(x)%U))
def interval(x,y,s=10):
    unit=10**(35-s)
    return decimal(unit*(x//unit))[:s-35],decimal(unit*ceil(y,unit))[:s-35]
def balls(row):
    return [(F(v)-F(e),F(v)+F(e)) for v,e in re.findall(r'\[([^ ]+) \+/- ([^\]]+)\]',row)]
def atan(m,n):
    return sum(F((-1)**i,m**(2*i+1)*(2*i+1)) for i in range(n))
# Machin's identity. The signs of the powers are opposite at the endpoints.
p=16*atan(5,34)-4*atan(239,11)
P=16*atan(5,35)-4*atan(239,10)
p,P=F(floorf(p),U),F(ceilf(P),U)
assert 3<p<P<4 and P-p<=F(2,U)
(k,K),(l,L)=balls(next(row for row in Path('endpoint111.log').read_text().splitlines()
            if row.startswith('PASS physical log constants K, L')))
b,d=l-K,L-k
assert 241<k<K<242 and 4503063780<b<d<4503063781
J=[balls(row) for row in Path('multi115.log').read_text().splitlines() if row.startswith('J ')]
assert len(J)==11 and all(len(t)==2 for t in J)
def coeff(parity,j):
    if not j:return (U,U) if parity else (U+floorf(2*k/d),U+ceilf(2*K/b))
    (x,y),(z,w)=J[j]
    a,A=sorted([(-1)**(j+1)*x,(-1)**(j+1)*y])
    r,R=sorted([(-1)**(parity+1)*z,(-1)**(parity+1)*w])
    assert a+r>0
    return floorf((a+r)*2**j*p**(2*j-1)/d),ceilf((A+R)*2**j*P**(2*j-1)/b)
coef=[[coeff(i,j) for j in range(11)] for i in (0,1)]
def jet_table():
    R=F('.202895118378028313')
    fac=F('.0485')/(R**229*factorial(227))
    g,G=floorf(fac*(2*p**2)**228/d),ceilf(fac*(2*P**2)**228/b)
    f,F1=floorf(2*p**2/R),ceilf(2*P**2/R)
    assert F1<98*U
    for a in range(225,2301):
        n=a+4
        m=n-2
        t=isqrt(n*U*U)
        v=-ceil(G*U,n*t)
        w=-(g*U//(n*(t+1)))
        for j,(lower,upper) in enumerate(coef[n%2]):
            den=prod(range(m+1-j,m+1))
            v+=lower//den
            w+=ceil(upper,den)
        if a==225:
            assert w<0
            v,w=-w,-v
        else:assert v>U
        weight=a*(a+1)*(a+2)
        yield a,(weight*v//D,ceil(weight*w,D))
        g,G=g*f//((m+1)*U),ceil(G*F1,(m+1)*U)
T=dict(jet_table())
assert scaled('10.22615')*225<T[225][0]<=T[225][1]<scaled('10.22617')*225
assert all(t>15*a*U for a,(t,_) in T.items() if a>225)
assert B*U<T[N][0]<=T[N][1]<(B+1)*U
assert all(t>T[N][1] for a,(t,_) in T.items() if a>N)
assert 2301**3>D*(B+1) and all(t<B*U for a,(_,t) in T.items() if a<N)
print('PASS minimum at 225 and hidden threshold at 2048',*interval(*T[N],8))
def powers(q):
    # Enclose q^(j/2048) at all retained bins by repeated square roots.
    l=u=q
    for _ in range(11):
        l,u=isqrt(l*U),isqrt(u*U)+1
    x=y=U
    ans=[]
    for j in range(N):
        ans.append((x,y))
        x,y=x*l//U,ceil(y*u,U)
    assert x<=q<=y
    return ans
def debit(a,q,full):
    # Enclose C_a = eta_a sqrt(B^2-T_a^2) or eta_a B.
    # Seven terms of eta^2 and a geometric tail bounded using the first denominator.
    lo=hi=0
    x=y=U
    for j in range(1,8):
        x,y=x*q//U,ceil(y*q,U)
        dn=(a+j*N)**2
        lo+=a*a*x*x//dn
        hi+=ceil(a*a*y*y,dn)
    hi+=ceil(a*a*y*y*q*q,(a+8*N)**2*(U*U-q*q))
    t,w=T[a] if full else (0,0)
    l=isqrt(lo*((U*B)**2-w*w))//U
    u=isqrt(hi*((U*B)**2-t*t))//U+1
    return l,u
def check(full,s1,s2,d1,d2):
    lo,hi=scaled(s1),scaled(s2)
    p1,p2=powers(lo),powers(hi)
    def tol(a,q,p):
        t,w=T[a]
        c,C=debit(a,q,full)
        x,y=p[a]
        assert t>C
        return x*(t-C)//(a*U),ceil(y*(w-c),a*U)
    l,h=225,N-1
    # C<=qC'<=C/(1-q^2), by the decreasing tilt of geometric weights.
    assert l*T[l][1]<(N+l)*debit(l,lo,full)[0]
    assert h*T[h][0]*(U*U-hi*hi)>(h*(U*U-hi*hi)+N*U*U)*debit(h,hi,full)[1]
    x1,x2=tol(l,lo,p1),tol(l,hi,p2)
    y1,y2=tol(h,lo,p1),tol(h,hi,p2)
    print('checks',*interval(*x1),*interval(*y1),*interval(*x2),*interval(*y2))
    assert x1[0]>y1[1] and x2[1]<y2[0]
    lbound=max(x2[0],y1[0])
    ubound=min(x1[1],y2[1])
    print('bracket',s1,s2,*interval(lbound,ubound))
    assert scaled(d1)<lbound<=ubound<scaled(d2)
    other=min((p1[a][0]*(T[a][0]-debit(a,hi,full)[1])//(a*U),a) for a in range(l+1,h))
    assert other[0]>scaled(d2)
    print('PASS',('total' if full else 'tail'),'budget, only 225 and 2047 bind, remaining bins above',interval(other[0],other[0],7)[0])
check(True,'.040155811','.040155813','4.39824697','4.39824714')
check(False,'.040671218','.040671220','4.36845400','4.36845418')
