"""Exact constant checks in taper1500.md."""
from fractions import Fraction as Q
from math import comb
if not __debug__: raise RuntimeError("Enable assertions")
d=Q('0.0015')
r,b,u,t=map(Q,['.03872','.28095','.29182','.304'])
assert 0<r and r*r<d and b*b<2*r+d and u<(1+r)*b and b>Q('.28')
assert (1-b)**2-d<2*t-t*t and 0<u<t<Q('.31')
h=Q('.015')
assert (t-u)*(1-u)/(2*u)<h
def M(n):return Q(1,(n+1)*(n+2))
def I(n):
    c=Q('.31')
    return M(n)-c**(n+1)/(n+1)+c**(n+2)/(n+2)
def L(n):return sum(comb(n,i)*M(i) for i in range(n+1))
def F(fn,k=1):
    return sum(Q(c,k**j)*fn(j) for j,c in enumerate([35,-84,70,-20],4))
Ft=F(lambda j:1,3)
assert Ft<Q('.174') and Q('.174')+h/I(1)<Q('.31')
assert F(I,2)>h and F(L,4)<Q('.139') and F(M)<Q('.139')
assert L(1)/I(1)<Q('5.5')
assert F(I,3)>Q('.0076') and F(L,3)<Q('.194')
assert Q('5.5')/(1-Q('.174'))<Q('6.7')
v=sum(comb(4,i)*I(i) for i in range(1,5))
V=sum(comb(4,i)*L(i) for i in range(1,5))
assert V/v<13 and 15*h/v<Q('.31')
assert h/I(4)<1
e=Q('.0631')
assert 2*h/Q('.69')**2<e
assert Q('.5')-Q('.0017')-Q('.31')**2-2*e>Q('.275')
X,c=Q('.15'),Q('.262')
assert 1-2*X==Q('.70')
assert c*c+4*X*c>Q('.225')
low=Q('.5')-2*Q('.70')*c+c*c
assert low>Q('.20')
t=Q('.18')
assert X*(1-t)-t/4-t*(1-t)/2>0
assert Q('.20')+2*t-t*t-Q('.5')>0
def check(baseline,budget,slope,l,r):
    A,B,C,l,r=map(Q,(baseline,budget,slope,l,r))
    def upper(t):
        return B+(X-Q('.5')+A)*t+t*t/2+max(0,C*t-1)*B
    assert upper(l)<0 and upper(r)<0
    assert Q('.5')-2*(r-l)+r*r-l*l<Q('.275')
check('.139',h,'5.5','.1','.24')
check(0,h,13,'.1','.24')
check('.194',h-Q('.0076'),'6.7','.07','.205')
print('PASS: exact constants for tapered clipping at',d)
