'''Arb Taylor enclosure for 64 consecutive height and center signs on the entire subcritical range.
Python 3.12, python-flint 0.9.0. Run python -B jets97.py. The balls below
enclose polynomials on the unit interval [-1,1] by direct interval evaluation.
All operations return enclosures. Only the exponential of affine data is used.'''
from flint import arb_poly as P,arb as D,arb_series as R,ctx
from math import factorial
ctx.prec=284
M=53
ctx.cap=M
ball=D(0,1)
def need(c):
 if not c:raise ArithmeticError
def scalar(x):return x.p if isinstance(x,T) else x
class T:
 def __init__(x,p):x.p=p if isinstance(p,P) else P([p])
 def __add__(x,y):return T(x.p+scalar(y))
 __radd__=__add__
 def __neg__(x):return T(-x.p)
 def __sub__(x,y):return T(x.p-scalar(y))
 def __rsub__(x,y):return T(-x.p+scalar(y))
 def __mul__(x,y):
    t=x.p*scalar(y)
    if len(t)>M:
        err=t.right_shift(M)(ball)*ball
        t=t.truncate(M)+err
    return T(t)
 __rmul__=__mul__
 def __truediv__(x,y):
    if type(y)==int:return T(x.p*(1/D(y)))
    return x*T(scalar(y)).inv()
 def __rtruediv__(x,y):return x.inv()*y
 def value(x):return x.p(ball)
 def __gt__(x,y):return x.value()>y
 def __lt__(x,y):return x.value()<y
 def inv(x):
    den=x.value()
    need(abs(den)>0)
    v=P((1/R(x.p)).coeffs())
    return T(v+(1-x.p*v)(ball)/den)
 def sqrt(x):
    v=P(R(x.p).sqrt().coeffs())
    d=x.value().sqrt()+v(ball)
    need(d>0 and x>0)
    return T(v+(x.p-v*v)(ball)/d)
 def exp(x):
    need(len(x.p)<=2)
    v=P(R(x.p).exp().coeffs())
    return T(v+x.value().exp()*ball*(x.p[1]*ball).abs_upper()**M/factorial(M))
def jets(L,n):
 r=(-L).exp();s=(-L/2).exp()
 if L<D('.30'):
    need(L>D('-.30') and 2*10**58 < factorial(47))
    a=b=D('0','1e-58')
    for j in range(45,-1,-1):
        a=T(1/D(factorial(j+1)))-L*a
        b=T(1/D(factorial(j+2)))-L*b
 else:
    a=(1-r)/L;b=(1-a)/L
 B=((1+r+4*s)*a-s*(1+r)/2)/(a+s/2)
 z=-2/(B+(B*B-4*r).sqrt())
 u=1/(2+2*s);v=u+D('.5')
 ku=u*a-b;kv=v*a-b
 A=2*(v*(1-v)/kv-u*(1-u)/ku)
 if not (ku<0 and kv>0 and A>0 and z<0):return 0
 y=[T(0),T(1)]
 U=[u];V=[v];E=[1-u+r*u];F=[1-v+r*v]
 zp=[T(1)]
 for i in range(n+1):zp.append(zp[-1]*z)
 eps=1-zp[2];geom=T(1)
 w=[1-r*zp[i] for i in range(n+1)];g=[T(0)]
 for m in range(1,n+1):
    def term(t,e,k):
        if m==1:return T(0),T(0),(1-t[0]+r*t[0]*zp[m])/k
        h=-sum(i*t[i]*e[m-i]*g0[i] for i in range(1,m))/m
        b=sum(t[i]*g[m-i]*g0[i] for i in range(1,m))
        return h,-(h+b)/k,(1-t[0]+r*t[0]*zp[m])/k
    g0=[(eps if m%2==0 and i%2==0 else 1) for i in range(m)]
    h,u0,u1=term(U,E,ku);g1,v0,v1=term(V,F,kv)
    if m>1:
        c=sum((V[i]*V[m-i]-U[i]*U[m-i])*g0[i] for i in range(1,m))
        a0=(1-zp[m])*(2*(v*v0-u*u0)+c)+2*zp[m]*(v0-u0)
        den=A*(geom if m%2 else 1-zp[m-1])*(1-r*zp[m+1])
        y.append(-a0/den)
        if not y[-1]>0:return m-1
        if m%2:geom+=zp[m-1]
    f=eps if m%2 and m>1 else 1
    U.append(u0*f+u1*y[m]);V.append(v0*f+v1*y[m])
    if not -(U[-1]+V[-1])>0:return m-1
    E.append(h*f*L-E[0]*U[m]);F.append(g1*f*L-F[0]*V[m])
    g.append(w[m]*y[m])
 return n
def cover(pair):
 a,b=pair
 try:
    L=T(P([D(a+b)/2000000,D(b-a)/2000000]))
    if jets(L,64)==64:return [(a,b)]
 except ArithmeticError:
    pass
 need(b-a>1)
 m=(a+b)//2
 return cover((a,m))+cover((m,b))
if __name__=='__main__':
 from concurrent.futures import ProcessPoolExecutor
 top=3830017
 need(D(top)/4000000>(D(top)/2000000).tanh())
 cuts=list(range(0,3200000,100000))+list(range(3200000,3760000,40000))+[3760000,3780000,3800000,3820000,top]
 with ProcessPoolExecutor(max_workers=4) as pool:
    cells=[x for t in pool.map(cover,zip(cuts,cuts[1:])) for x in t]
 need(cells[0][0]==0 and cells[-1][1]==top and all(a<b for a,b in cells))
 need(all(x[1]==y[0] for x,y in zip(cells,cells[1:])))
 print('PASS critical rate below 3.830017')
 print('PASS complete coverage by',len(cells),'Taylor enclosures from 0 to 3.830017')
 print('PASS 64 consecutive strict height and center signs at every positive subcritical rate')
 print('Right endpoints in millionths',*(b for a,b in cells))
