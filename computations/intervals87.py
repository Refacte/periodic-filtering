"""Uniform certificates for a rectangle of rates, with two c windows.
Standard library only. All arithmetic is integer or Fraction, including probes.
Run python -B -S intervals87.py. See Section 119 of the manuscript.
"""
from fractions import Fraction as F
from functools import lru_cache

def check(p):
    if not p:
        raise ArithmeticError('inconclusive certificate')

@lru_cache(None)
def E(x):
    # Enclose exp(-x) by even and odd Taylor sums at x/16,
    # evaluated by integer Horner with directed rounding, then squared four times.
    x=F(x)
    check(0<=x<=11)
    T=1<<128
    n,d=x.numerator,16*x.denominator
    def poly(k):
        lo=hi=T
        for j in range(k,0,-1):
            lo,hi=T+(-n*hi)//(j*d),T-(n*lo)//(j*d)
        return lo,hi
    a,b=poly(25)[0],poly(24)[1]
    check(0<a<=b)
    for _ in range(4):
        a,b=(a*a)//T,-((-b*b)//T)
    check(0<a<=b<=T)
    return F(a,T),F(b,T)

POS = [
(101816304331,9858665795805),
(99934230990353,99941717661993),
(1078657647582,4317105432577),
(20782396633538,20924575053052),
(1222727165129,1288414919133),
(11437599530205,11486729557395),
(7195188616096,7319086740953),
(9258608056947,10057148365590),
(5972449240011,9686525365250)]
NEG = [
(101816306221,9858665828531),
(99936836626986,99940698306526),
(2023147090769,3948968887602),
(99939680420790,99940448884798),
(2129437496659,2473432949771),
(99940112012218,99940426396499),
(2138767695142,2277152310923),
(84575619922711,89568734366478),
(-1323695161207,-860918243262),
(11791516515805,11895375956542),
(6936997837101,7091513605287),
(9356035395591,10177083117353),
(5939770232748,9621032876872)]

delta=F(1,10**5)
eta=F(1,100)
H=(F('.999286'),F('.99948'))
L=(F(0),F('.1'))
U=(F(0),F('.22'))
head=(F(0),F(1,10**12))
tail=(1-F(1,10**18),F(1))
def weights(c,k):
    # Slow fraction is c/(c+exp(-(a-s)k)).
    vals=(E(9+2*delta)[0]**k,E(9-2*delta)[1]**k)
    lo,hi=c*(1-eta),c*(1+eta)
    return lo/(lo+max(vals)),hi/(hi+min(vals))

def kernel(x,y,w,t,a,s):
    def component(b):
        l,h=E(b*t)
        u,v=E(b)
        z=t*(1-y)
        return l-z*v,h-z*u
    A=component(a)
    S=component(s)
    q=(1-t)*(1-x)
    return tuple((1-w)*A[i]+w*S[i]-q for i in [0,1])

def roots(x,y,w,a,s):
    # One specified extreme. Find a certified negative probe then
    # keep nested certified subintervals on the two sides of its minimum.
    check(x<1 and y<1)
    def value(t):return kernel(x,y,w,t,a,s)
    l,r=F(0),F(1)
    m=None
    for _ in range(60):
        u,v=(2*l+r)/3,(l+2*r)/3
        U,V=value(u),value(v)
        if min(U[1],V[1])<0:
            m=u if U[1]<V[1] else v
            break
        if U[1]<V[0]:r=v
        else:l=u
    check(m is not None and value(m)[1]<0)
    def locate(p):
        if (x if p==0 else y)<=0:
            return p,p
        outside,inside=p,m
        for _ in range(32):
            t=(outside+inside)/2
            u,v=value(t)
            if u>0:outside=t
            elif v<0:inside=t
            else:raise ArithmeticError("ambiguous root probe")
        check(0<outside<1 and value(outside)[0]>0 and value(inside)[1]<0)
        return outside,inside
    return locate(F(0)),locate(F(1))

@lru_cache(None)
def hat(x,y,W,inner):
    # K_b is decreasing in b for y >= 0. For y < 0 verify the derivative
    # sign at the one actual test point needed below.
    d=-delta if inner else delta
    check(0<=W[0]<=W[1]<=1)
    p=-d if y<F('-.01') else d
    z=[roots(x,y,w,10+d,1+p) for w in W]
    if inner:
        l=max(Z[0][1] for Z in z)
        r=min(Z[1][1] for Z in z)
    else:
        l=min(Z[0][0] for Z in z)
        r=max(Z[1][0] for Z in z)
    check(0<=l<r<=1)
    if y<0:
        check(x>0 and r==1 and (10-delta)*(1-l)>-y)
        if p==d:check((1-delta)*(1-l)>-y)
        else:
            b=(1+delta)*(1-l)
            check(0<b<1 and 1/(1-b)<1-y)
        for w in W:
            v=kernel(x,y,w,l,10+d,1+p)
            check(v[1]<0 if inner else v[0]>0)
    return (r-l)*(2-r-l),(r-l)*(r+l)

def face(X,Y,Z,A,B):
    margins=[]
    for i in [0,1]:
        q=hat(X[1-i],Y[i],A,i==0)[1]
        u=hat(Y[i],Z[1-i],B,i==0)[0]
        margins.append((1-2*i)*(q+u-1))
    check(min(margins)>F(9,10**7))
    return margins

def region(c,table,first):
    I={first-1:H,6:U}
    check(first in [-7,-3] and first+len(table)==6)
    for j,(l,r) in enumerate(table,first):
        check(l<r<10**14)
        I[j]=F(l,10**14),F(r,10**14)
        check(r<0 if j==1 and first==-7 else l>0)
    check(L[0]<=I[first][0] and I[first][1]<=L[1])
    check(U[0]<=I[5][0] and I[5][1]<=U[1])
    check(weights(c,first-1)[1]<head[1] and weights(c,5)[0]>tail[0])
    margins=[]
    for j in range(first,6):
        margins+=face(I[j-1],I[j],I[j+1],weights(c,j-1),weights(c,j))
    if first==-7:
        a,b=c*(1-eta),c*(1+eta)
        # Bound beta/P by multiplying by 1+c and testing an affine function at both ends.
        for z in (a,b):
            one=E(10+delta)[0]+z*E(1+delta)[0]
            two=E(10-delta)[1]**2+z*E(1-delta)[1]**2
            u=(1-I[0][0])*(1+z)-2*one*(1-I[1][1])+two*(1-I[2][0])
            check(u< -F(1,20)*(1+z))
    return margins

if __name__=='__main__':
    margins=face(H,L,H,head,head)+face(L,H,L,head,head)+face(U,U,U,tail,tail)
    margins+=region(F(1,2),NEG,-7)+region(F(1000),POS,-3)
    check(len(margins)==50)
    print("PASS 50 uniform face tests with margin above 9e-7")
    print("PASS a in [9.99999,10.00001], s in [.99999,1.00001]")
    print("PASS 990 <= c <= 1010 all positive")
    print("PASS .495 <= c <= .505 single negative tap below -P_M/20")
