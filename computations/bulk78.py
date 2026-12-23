"""Auxiliary unit-lattice calculation.
Rational reference implementation. Very conservative complexity constants.
The interval calculation uses no floating point or external math library.
"""
from fractions import Fraction as F
from math import ceil,comb,factorial
from functools import lru_cache
from inverse76 import Box,box,check,wide,bits,swift

cap=F(1,2**25)
r0=F(1,1024)
def mid(v):return (v.l+v.r)/2
def widen(v,t):return Box(v.l-t,v.r+t)
def rnd(x,p):
    n=1<<p
    return F(round(x*n),n)
def out(b,p):
    n=1<<p
    return Box(F(int(b.l*n//1),n),F(ceil(b.r*n),n))

def roots(u,v):
    d=1+u-v
    m=(F(1,2)-v)/d
    return m-d/4,m+d/4

def decay(t,p):
    if t<0:return 1/swift(box(-t),p+4*ceil(-t)+4)
    return swift(box(t),p)

@lru_cache(maxsize=512)
def weights(n,k):
    """Sum over offsets 0,...,n-1 from k+1 evenly spaced sites.
    Integrate each Lagrange basis against counting measure."""
    check(n>k>=1)
    S=[]
    for d in range(k+1):
        S.append((n**(d+1)-sum(comb(d+1,j)*S[j] for j in range(d)))//(d+1))
    sums=[F(y)*F(k,n-1)**d for d,y in enumerate(S)]
    # Master polynomial in the scaled coordinate, then synthetic division.
    t=[1]
    for i in range(k+1):
        t=[a-i*b for a,b in zip([0]+t,t+[0])]
    w=[]
    for i in range(k+1):
        row=[t[-1]]
        for a in t[-2:0:-1]:row.append(a+i*row[-1])
        check(t[0]==-i*row[-1])
        w.append(sum(a*b for a,b in zip(sums,reversed(row)))/
                 (factorial(i)*factorial(k-i)*(-1)**(k-i)))
    check(sum(w)==n)
    return tuple(w)

class Slow:
    def __init__(self,B):
        self.B=tuple((F(a),F(l)) for a,l in B)
        check(self.B and all(a>0 and 0<l<=cap for a,l in self.B))
        check(sum(a for a,l in self.B)<=1)
        self.l=min(l for a,l in self.B)
        self.amin=max(a*l for a,l in self.B if l==self.l)
        self.beta=max(1,bits(sum(a*l for a,l in self.B)/self.amin))
        self.guard=40+bits((1+1/self.l**3)/self.amin)
        self.single=all(l==self.l for a,l in self.B)
        self.panels=0
        self.calls=0

    def value(self,x,d,p):
        return sum((a/l**d*decay(x*l,p+self.guard) for a,l in self.B),Box(0))

    def coefficients(self,x,p):
        # The common phase is removed on the real line as in BU.
        coeff=[a*l*decay((l-self.l)*x,p+self.guard) for a,l in self.B]
        den=sum(coeff,Box(0))
        check(den.l>0)
        return [(t/den,l) for t,(_,l) in zip(coeff,self.B)]

    def update(self,x,y,u,v,p):
        # A secant extrapolation at zero of P divided by the local density.
        coeff=self.coefficients(x,p)
        def sec(pair):
            a,b=pair
            return sum((f*(a*decay(l*b,p+self.guard)-b*decay(l*a,p+self.guard))/
                        ((b-a)*l*l) for f,l in coeff),Box(0))
        left=sec(roots(u,v))
        right=sec(tuple(t-1 for t in roots(y,u)))
        val=u+F(8,5)*(left-right)
        check(wide(val)<=F(1,1<<p))
        val=rnd(mid(val),p)
        check(abs(val)<=r0)
        return val

    @lru_cache(maxsize=128)
    def steady(self,p):
        check(self.single)
        u=F()
        for _ in range(2*p+2):
            y=self.update(F(),u,u,u,p)
            # Residual bound for fixed point including rounding error.
            e=3*(abs(y-u)+F(1,1<<p))
            if e<=F(1,1<<(p-4)):return u,e
            u=y
        raise ArithmeticError("constant-velocity iteration")

    def cone(self,x,k,p):
        """Midpoints after k synchronous rounds. Error ≤ 3*2^-p per site."""
        x=F(x)
        vec=[F()]*(2*k+2)
        for i in range(k):
            vec=[self.update(x+j-k+i+1,*vec[j:j+3],p)
                 for j in range(len(vec)-2)]
        return tuple(vec)

    def velocity(self,x,p):
        if self.single:
            u,e=self.steady(p+12)
            return u,u,e
        u,v=self.cone(x,2*p+4,p+8)
        return u,v,F(1,1<<p)

    def area(self,x,u,v,p):
        # Integral of f times the zero-endpoint reference curve.
        a,b=roots(u,v)
        def P(y):return self.value(x+y,1,p)
        def T(y):return self.value(x+y,2,p)
        return u*P(0)-v*P(1)+T(0)-T(1)-2*T(a)+2*T(b)

    def prices(self,x,p):
        x=F(x)
        u,v,err=self.velocity(x,p+16)
        a,b=roots(u,v)
        # m = -K'(x+) and d = K(x).
        slope=(self.value(x+b,1,p+16)-self.value(x+a,1,p+16))/(b-a)
        m=self.value(x,0,p+16)+slope
        d=self.value(x,1,p+16)-self.value(x+a,1,p+16)+a*slope
        # Secant slopes are means of P' with Lipschitz constant ≤1.
        m,d=out(widen(m,16*err),p+6),out(widen(d,16*err),p+6)
        check(max(wide(m),wide(d))<=F(1,1<<p))
        return m,d,Box(u-err,u+err)

    def geometric(self,x,p):
        check(self.single)
        b=p+bits(1/self.l)+16
        u,e=self.steady(b)
        total=self.area(F(x),u,u,b)/(1-decay(self.l,b+self.guard))
        # A velocity perturbation e costs ≤10 e times the integrated density.
        return out(widen(total,10*e),p+4)

    def site(self,x,k):
        self.calls+=1
        u,v=self.cone(F(x),k,5*k+12)
        val=out(widen(self.area(x,u,v,5*k+12),F(30,1<<(5*k+12))),5*k+8)
        check(wide(val)<=F(1,1<<(4*k)))
        return val

    def panel(self,x,n,k,oracle=None):
        x=F(x)
        check(n>=1)
        fun=self.site if oracle is None else oracle
        if n<=k+1:return sum((fun(x+i,k) for i in range(n)),Box(0))
        check(x>=4*(k+2) and (n-1)*256*self.beta<=x)
        self.panels+=1
        w=weights(n,k)
        ans=sum((a*fun(x+F(i*(n-1),k),k) for i,a in enumerate(w)),Box(0))
        radius=x/(64*self.beta)
        ratio=(n-1)/(radius-(n-1))
        return widen(ans,22*n*ratio**(k+1))

    def summed(self,x,p):
        """BU. Complexity reference path. Large constants for mixed rates."""
        M=ceil((p+10)/self.l)
        k=4*(p+bits(M+1)+20)
        cur=F(x)
        res=Box(0)
        left=M
        while left:
            n=min(left,1 if cur<4*(k+2) else 1+int(cur/(256*self.beta)))
            res+=self.panel(cur,n,k)
            cur+=n
            left-=n
        err=F(1,1<<(p+10))+10*M*r0*F(31,50)**k
        return out(widen(res,err),p+5)

    def price_and_tail(self,x,p):
        """Return enclosures for -K', K and S, width at most 2^-p."""
        m,d,u=self.prices(F(x),p+6)
        total=self.geometric(x,p+6) if self.single else self.summed(x,p+6)
        ans=out(total-d*u,p+5)
        check(max(wide(a) for a in [m,d,ans])<=F(1,1<<p))
        return m,d,ans
