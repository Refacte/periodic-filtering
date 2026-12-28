"""Second test of the 290 separating polynomials. Exact rational arithmetic
after a shared interval input stage. No Gram inverse code or Descartes test.
"""
import io,contextlib
from fractions import Fraction as F
from math import comb
with contextlib.redirect_stdout(io.StringIO()):
    from cone126 import B, b, rho, U, C, d, loss
if not __debug__:raise RuntimeError
def inner(a,b):return sum(x*y for x,y in zip(a,b))
def orth(y,u):return [z-v*inner(y,u)/inner(u,u) for z,v in zip(y,u)]
def divide(a,x):
    q=[F(0)]*(len(a)-1)
    for i in range(len(a)-1,0,-1):
        q[i-1]=a[i]+(0 if i==len(a)-1 else q[i]*x)
    assert a[0]+x*q[0]==0
    return q
def price(n,k,prim):
    deg=10+k+prim; l=n+prim
    s=sum((-1)**(deg-i)*comb(deg,i)*(1-rho**(i-l))/(l-i) for i in range(deg+1))
    h=s*10**(30+k)/b
    if prim:h*=B(n+1)/11
    assert h.overlaps(U(n,k,prim))
    return h
def edges(r):
    D=10**11
    # Use the approximate values only to propose endpoints and test inclusion.
    a=int(float((r*D).lower()))-4
    z=int(float((r*D).upper()))+4
    assert r*D>a and r*D<z
    return F(a,D),F(z,D)
total=0
for p,k,Q,X,last in [(0,0,'42.55',1091,325),(0,4,'1165',1063,316),
                     (1,0,'42.09',1082,325),(1,4,'882.6',1056,316)]:
    x=F(X,1000);prices={i:B(Q)*price(i,k,p) for i in range(227,601)}
    for m in range(249,last+1):
        j=227+(m+1)%2; ns=list(range(j,j+21,2))+[m]; J=[(i-j)//2 for i in ns]
        box=[edges(((d[i] if i<m else -C(i))+prices[i])/loss(i,p)) for i in ns]
        w=[x**r for r in J]
        v=orth([x**r*r for r in J],w)
        c=orth(orth([-(a+b)/2 for a,b in box],w),v)
        a=[F(0)]*(J[-1]+1)
        for i,y in zip(J,c):a[i]=y
        quotient=divide(divide(a,x),x)
        assert min(quotient)>0 and c[-1]>0
        worst=sum(max(y*l,y*r) for y,(l,r) in zip(c,box))
        assert worst<0 and worst**2>F(100008,100000)**2*inner(c,c)
        total+=1
    assert all(C(i)>prices[i]+loss(i,p) for i in range(last+1,600))
    print('PASS positive quotient and strict gap',p,k,last-248,'through',last)
assert total==290
print('PASS 290 exact factorizations and box separations, direct rows through 599')
