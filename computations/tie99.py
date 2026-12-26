'''The Jacobian on the entire tie cell. Integer proof after recheck96.'''
import recheck96 as a
from math import factorial
from fractions import Fraction as Q
from recheck96 import r,need,S,rootbound
need(a.D.norm()<=S)
def add(p,q):return (p[0]+q[0],p[1]+q[1])
def mul(p,q):return (p[0]*q[0]+p[1]*q[1]*a.D,p[0]*q[1]+p[1]*q[0])
def scale(c,p):return (c*p[0],c*p[1])
h=(2*(a.l-a.m),2*(a.k-1))
v=(2*(a.m+a.l)-2,2*(a.k+1))
d=a.L.div(4)
y=scale(d*d,mul(h,h))
need(sum(t.norm() for t in y)<16*S)
def entire(j):
    need(2*16**43*S<factorial(86))
    p=(r(0),r(0))
    for i in range(42,-1,-1):
        p=add(mul(y,p),(r(1,factorial(2*i+j)),r(0)))
    return (p[0].pad(1),p[1].pad(1))
s=entire(1)
c=entire(0)
f=add(add(mul(h,h),mul(v,v)),(r(-4),r(0)))
x,b=add(mul(f,s),scale(2*d.inv(),mul(v,add(c,scale(-1,s)))))
u=-(b*rootbound(a.G,a.p))
def lower(t):return 2*t.c[0]-t.norm()
def bound(n):
    p=Q(lower(u.row(0)),S)
    t=Q(1)
    for j in range(1,n):
        t=t*2*(n+1-j)/(2*(n+1-j)-3)
        p+=min(0,Q(lower(u.row(j)),S))*t*Q(93,100)**j
    return p-4*n*n*Q(93,100)**n*Q(x.tail(n)+u.tail(n),S)
need(93*36**2<100*35**2)
need(bound(35)>Q(7,2))
for n in range(1,35):
    v=a.q[n]*(x.row(n)-u.row(n))+sum(a.b[n-j]*a.q[j]*u.row(j) for j in range(n))
    a.pos(v)
print('PASS first 34 Jacobian signs on [1.1375,1.1575]')
print('PASS all higher scaled Jacobian coefficients exceed 7/2')
