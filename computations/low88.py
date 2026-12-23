'''Finite lag-budget proof for 0 <= rate <= 0.7.
Only integers (fixed-point enclosures) in all certificate inequalities.
Floating estimates propose probes and never certify an inequality.
Run python -B -S low88.py. No input files.'''
import math
from functools import lru_cache

def check(b, msg='certificate inconclusive'):
    if not b: raise ArithmeticError(msg)

T=10**24
class I:
    __slots__=('a','b')
    def __init__(self,a,b=None):
        self.a=a
        self.b=a if b is None else b
        check(type(a)==int and type(self.b)==int and a<=self.b)
    def __neg__(x): return I(-x.b,-x.a)
    def __add__(x,y):
        if type(y)==int: return I(x.a+T*y,x.b+T*y)
        return I(x.a+y.a,x.b+y.b)
    __radd__=__add__
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if type(y)==int:
            return I(x.a*y,x.b*y) if y>=0 else I(x.b*y,x.a*y)
        v=(x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b)
        return I(min(v)//T,-((-max(v))//T))
    __rmul__=__mul__
    def __truediv__(x,y):
        if type(y)==int:
            check(y>0)
            return I(x.a//y,-((-x.b)//y))
        return x*y.inv()
    def inv(x):
        check(x.a>0)
        return I(T*T//x.b,-((-T*T)//x.a))
    def __rtruediv__(x,y):return x.inv()*y
    def __pow__(x,k):
        check(type(k)==int and k>=0)
        if k==0:return I(T)
        if k==1:return x
        p=x**(k//2)
        return p*p if k%2==0 else p*p*x
    def sqrt(x):
        check(x.a>=0)
        return I(math.isqrt(x.a*T),math.isqrt(x.b*T)+1)
    def mid(x):return (x.a+x.b)/(2*T)
    def __repr__(x):return str((x.a/T,x.b/T))
def R(a,b=1):return I(T*a)/b
def span(l,u):return I(l.a,u.b)
def pos(x):
    if x.a<=0:raise ArithmeticError('expected positive, got '+repr(x))
def lt(x,y):pos(y-x)
def unit(x):pos(x);lt(x,1)
def inside(x,a,b):lt(a,x);lt(x,b)
def maxabs(x):return I(max(-x.a,x.b))

# f_k(z) = sum_{i>=0} (-z)^i/(k+i)!,
# g(z) = sum_{i>=0} (i+1)(-z)^i/(i+2)!.
# Degree 22. On |z|<=1 the remaining tail is < 2/23! < 10^-21.
@lru_cache(None)
def coeff(n,k,g):return R((n+1 if g else 1),math.factorial(n+k))
def series(z,k=0,g=False):
    check(maxabs(z).b<=T and (not g or k==2))
    y=coeff(22,k,g)
    for i in range(21,-1,-1):y=coeff(i,k,g)-z*y
    return y+I(-1000,1000)
def expneg(z):
    # May evaluate endpoints separately by monotonicity.
    return span(series(I(z.b)),series(I(z.a)))
def params(l):
    h=l/2
    r=expneg(l);s=expneg(h)
    a=1/(2*(1+s));b=a+R(1,2)
    E=expneg(l*a)
    P=E*series(h,2)/2
    Q=E*series(h,2,True)/2
    # F(a) = a (f_2(l) - a f_2(l*a)).
    q=a*(series(l,2)-a*series(l*a,2))/(1-a+r*a)
    return l,r,s,a,b,E,P,Q,q

def probes(par,d,u,v,sgn):
    # Trial heights q+d*u, q+d*v. sgn=+1 requires two outer probes.
    l,r,s,a,b,E,P,Q,q=par
    ans=[]
    if sgn==1:
        z=R(1,4)
        t=a+z
        lt(-P*z+E*z*z*series(l*z,2)+d*((1-t)*u+r*t*v),0)
    for i,(t0,S,E0) in enumerate(((a,-P,E),(b,Q,E*s))):
        # Newton proposals for the root displacement per unit d
        c0,C,L,D,U,V,Y=t0.mid(),S.mid(),l.mid(),d.mid(),u.mid(),v.mid()*r.mid(),E0.mid()
        w=-((1-c0)*U+c0*V)/C
        for _ in range(7):
            z=L*w*D
            phi=sum((-z)**i/math.factorial(i+2) for i in range(14))
            psi=sum((-z)**i/math.factorial(i+1) for i in range(14))
            w-=(C*w+Y*D*w*w*phi+(1-c0-D*w)*U+(c0+D*w)*V)/(C+Y*D*w*psi+D*(V-U))
        # Check kernel sign at displaced root candidates by Taylor's formula.
        step=max(1,math.ceil(10**10*((l.b-l.a)+(d.b-d.a))/T))
        for _ in range(44):
            W=R(round(w*10**10)+(2*i-1)*sgn*step,10**10)
            t=t0+d*W
            F=W*S+E0*d*W*W*series(l*d*W,2)+(1-t)*u+r*t*v
            if (sgn*F).a>0:break
            step=step*3//2+1
        pos(sgn*F)
        if i==0:lt(t,a+R(1,4))
        else:lt(a+R(1,4),t)
        if sgn==-1:unit(t)
        ans.append(W)
    return ans

def face(par,d,sign,left,right,upper):
    # Center q+sign*d, other heights q-sign*d*left or *right.
    # upper=True checks the outward face of an amplitude strip.
    # upper=False checks its inward face, in the same orientation.
    sgn=sign if upper else -sign
    l,r,s,a,b,E,P,Q,q=par
    x,y=probes(par,d,-sign*left,R(sign),sgn)
    u,v=probes(par,d,R(sign),-sign*right,sgn)
    mass=y*(2*b+d*y)-x*(2*a+d*x)+v*(2-2*b-d*v)-u*(2-2*a-d*u)
    # Corrections for an outer bracket leaving [0,1] at a nonzero hat slope.
    if sgn==1:
        for c,w in [(a,x),(1-b,-v)]:
            if (c+d*w).a<0:
                # max(0,-c-dw)^2/d increases in d.
                hi=I(d.b)
                mass+=I(max(0,-(c+hi*w).a))**2/hi
    pos(-sgn*mass)

def trap(par):
    l,r,s,a,b,E,P,Q,q=par
    inside(q,R(8,100),R(96,1000))
    # C >= r*tau/2 from minimum curvature.
    lt(q*R(8,5),r/(2*(1+r)))
    # Orientation signs alternate. d_j=q*(3/5)^j.
    def rec(sign,lo,hi,depth):
        try:face(par,span(lo,hi),sign,R(5,3),R(3,5),True)
        except ArithmeticError:
            if depth==0:raise
            m=(lo+hi)/2
            return rec(sign,lo,m,depth-1)+rec(sign,m,hi,depth-1)
        return 1
    return rec(1,R(0),R(58,1000),9)+rec(-1,R(0),R(35,1000),9)

def witness():
    p=params(R(1,5));r,s,q=p[1],p[2],p[-1]
    a=[R(v,10**7) for v in [850000,627880,658442,644668,649665,648153,
                             649084,649125,649493,649738,650000,650000]]
    t=R(36734,100000)
    lt(a[0],q);lt(R(997,3000),s*t)
    for j in range(1,11):
        d=a[j]*t**j
        lt(d,q*R(3,5)**j)
        face(p,d,(-1)**(j+1),a[j-1]/(a[j]*t),t*a[j+1]/a[j],False)
    for sign in [-1,1]:
        for i in range(20):
            D=R(65,1000)*t**11
            face(p,span(D*i/20,D*(i+1)/20),sign,1/t,t,False)
    print('PASS fixed witness, ten initial faces and both infinite tails')


def compare(par,K=2):
    l,r,s,a,b,E,P,Q,q=par
    lt(R(49,100),r)
    lt(R(16,100),P);lt(R(16,100),Q)
    inside(a,R(24,100),R(30,100))
    A=(1-a)**2/P+(1-b)**2/Q
    C=r*(a*a/P+b*b/Q)
    D=s*(a*(1-a)/P+b*(1-b)/Q)
    d=A+C
    inside(d,R(49,10),R(53,10))
    k=D/d;L=A/d;H=C/d
    inside(k,R(29,100),R(31,100))
    pos(L-R(16,100))
    pos((L-R(16,100))*(H-R(16,100))-k*k)
    xi=2*k/(1+(1-4*k*k).sqrt())
    lt(xi,R(34,100))
    err=R(1,100000)
    # Interval Riccati recursion enclosing s*t_j
    Z=span(-err,err)
    W=I(0,T)
    for i in range(9):
        den=1+2*Z-(k+Z)*W
        pos(den)
        W=(k+Z)/den
        unit(W)
    lt(maxabs(W-xi),R(2,1000))
    # Require |s*t_j-xi|<0.0002 via comparison to same-coefficient fixed point.
    # |w-xi| <= [err(1+3xi)+xi*k*|next-xi|]/den.
    e=R(1)
    for i in range(10):
        e=(err*(1+3*xi)+xi*k*e)/(1-2*err-k-err)
    lt(e,R(2,10000))
    w=xi+I(-2*T//10000,2*T//10000)
    lt(w,R(34,100))
    t=w/s
    inside(t,R(32,100),R(47,100))
    u=(1-r)/2
    ideal=((1-xi**2+xi**4)*(1-u)**2+(s+xi)**2*(1-r)/4)/(1+xi**2)
    if K==3:
        z=r*r
        ideal=((1-xi**2+xi**4)*z**2+z*(1-z)*(1-(xi/s)**2)**2)/(1+xi**2)
    # Upper price in units d p_n y_n^2.
    upper=R(1006,1000)*(ideal.sqrt()+R(1,1000))**2
    lt(upper,R(9,10))
    # Stride two or three. Three buffer nodes on either side.
    v=I(T-T//100000,T+T//100000)
    c=r*r/2
    mask=[v,-v,c*v-1,1-c*v,-c,c]
    if K==3:
        lt(upper*t**4*R(11,10),R(99,1000)*r**2)
        mask=[v,-v,R(0),R(-1),R(1)]
    goal=R(0)
    term=R(1)
    for coeff in mask:
        goal+=coeff*term
        term=-term*t
    pos(goal)
    zero=R(0)
    rhs=[zero]*3+[m/s**i for i,m in enumerate(mask)]+[zero]*3
    pivot=L
    last=zero
    dual=zero
    for j,f in enumerate(rhs):
        if j:
            last=f-k*last/pivot
            pivot=(H if j==len(rhs)-1 else R(1))-k*k/pivot
        else:last=f
        pos(pivot)
        dual+=last**2/pivot
    pos(dual)
    lower=R(994,1000)*goal**2/dual
    lt(upper*w**2*R(11,10),lower)
    lt(lower,1)
    if K==2:
        lt(upper*t**4*R(11,10),R(99,1000)*r)
        lt(R(7,100),lower)
    return lower,upper

def verify():
    # Integer mesh of rate enclosures includes zero by normalization.
    count=sum(trap(params(span(R(i,100),R(i+1,100)))) for i in range(70))
    print('PASS alternating outer strip at small rates,',count,'rectangles')
    witness()
    for i in range(700):
        for K in (2,3):compare(params(span(R(i,1000),R(i+1,1000))),K)
    print('PASS 700 rate intervals for curvature, ratios and prices')
    for K in (2,3):
        lower,upper=compare(params(R(1,5)),K)
        lt(R(66,1000)*(R(997,3000)**2),10*R(1,5)*R(49,10)*R(65,1000)**2*lower)
        lt(R(18,100),lower)
    print('PASS fixed witness dominates 0.066 times (997/3000)^(2n) for short strides')

if __name__=='__main__':verify()
