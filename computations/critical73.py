"""Critical-rate refinement for the offline minimax filters. Rational supporting planes and box certificates.

Input is (gain, z=omega*T) in rational strings, A=9 sigma/(MT^2), and
scaled additive regret tolerance. The exact output uses the deficits and
the symbolic exponential tail. Optional SciPy only
proposes points and combinations. See also the slow ellipsoid fallback.
"""
from fractions import Fraction as F
from math import isqrt
from decimal import Decimal

def parse(s):
    if isinstance(s,str):
        if "/" in s:
            a,b=s.split("/")
            return F(Decimal(a))/F(Decimal(b))
        return F(Decimal(s))
    return F(s)

def encode(v):
    v=F(v)
    q=format(Decimal(v.numerator),"f")
    return q if v.denominator==1 else q+"/"+format(Decimal(v.denominator),"f")

from functools import lru_cache

def check(x):
    if not x:
        raise ArithmeticError("invalid input or certificate")

def bits(x):
    """Nonnegative integer b with 2**b >= x."""
    x=F(x)
    return max(0,x.numerator.bit_length()-x.denominator.bit_length()+1)

def decay(t,p):
    """dyadic with absolute error <= 2^-p for exp(-t), t>=0, p>=2"""
    check(t>=0 and p>=2)
    if t>=p:
        return F(0)
    k=bits(t)
    n=p+k+6
    u=1<<n
    x=t*u//(1<<k)
    a=u
    for j in range(n,0,-1):
        a=u-(a*x)//(j*u)
    for _ in range(k):
        a=(a*a)//u
    return F(a,u)

# An affine function is a tuple (value at zero, coefficients).
def dot(a,b):
    return sum((x*y for x,y in zip(a,b) if x and y),F())
def at(a,x):
    return a[0]+dot(a[1:],x)
def combine(pairs):
    return tuple(sum(c*v for c,v in zip(cs,col) if c and v)
                 for cs, col in combos(pairs))
def combos(pairs):
    c,a=zip(*pairs)
    return ((c,col) for col in zip(*a))

def threshold(N):
    """Rational lower approximation to (2/3) log 5."""
    return F(4,3)*sum(F(2,3)**(2*k+1)/(2*k+1) for k in range(N+3))

class Problem:
    def __init__(self,poles,A,eps,N=None):
        self.rates=tuple((parse(c),parse(z)/3) for c,z in poles)
        self.D=D=2*parse(A)
        eps=parse(eps)
        check(0<eps<=1 and D>=0 and sum(c for c,l in self.rates)==1 and
              all(c>0 and l>0 for c,l in self.rates))
        def tail(n):
            return F(4,5*(3*n+2)*7*25**n)
        if N is None:
            N=1
            while tail(N)>eps/2:
                N+=1
        check(isinstance(N,int) and N>=1)
        self.N=N
        self.cap=threshold(N)
        self.loss=tail(N) if any(l>self.cap for c,l in self.rates) else F()
        self.eta=eps-self.loss
        check(self.eta>0)
        self.L=3*N+2
        C=self.C=3*N+9
        d=self.d=2*N+5
        self.x=[F(j) for j in range(C+1) if j%3!=1]
        check(len(self.x)==d+2)
        self.p=p=bits(16*(d+2)*(256+32*D)/self.eta)
        self.h=h=F(1,1<<p)
        self.err=(d+2)*(256+32*D)*h
        self.unit=tuple(tuple(F(i==j) for j in range(d+1)) for i in range(d+1))
        self.zero=(F(),)*(d+1)
        self.data=[(l,min(l,self.cap),c/l,p+3+bits(max(1,1/(l*l)))) for c,l in self.rates]
        self.ev=lru_cache(maxsize=8192)(self._ev)
        self.q=[self.ev(x)[0] for x in self.x]
        a,b=self.ev(C+F(1,4))[0],self.ev(C+F(7,4))[0]
        right=(b-a)*F(2,3)
        Bc=a-right/4
        # Endpoint of the prescribed tail. Interior deficits are variables.
        self.defs=[self.zero]+list(self.unit[1:])+[(self.q[-1]-Bc,)+self.zero[1:]]
        B=[combine([(q,self.unit[0]),(-1,v)]) for q,v in zip(self.q,self.defs)]
        slopes=[(-1,)+self.zero[1:]]
        for j in range(d+1):
            m=1/(self.x[j+1]-self.x[j])
            slopes.append(combine([(m,B[j+1]),(-m,B[j])]))
        slopes.append((right,)+self.zero[1:])
        self.noise=[]
        for j in range(d+2):
            # D*(-beta)_+ . Clip lower by zero.
            a=combine([(D,slopes[j]),(-D,slopes[j+1])])
            self.noise.append([self.zero,(a[0]-8*h*D,)+a[1:]])

    def _ev(self,x):
        # Primitive, right derivative and integral to the right within this
        # exponential piece, the latter using the continued right rates.
        q=b=t=F()
        for l,r,c,p in self.data:
            v=c*decay(l*min(self.L,x)+r*max(0,x-self.L),p)
            a=r if x>=self.L else l
            q+=v
            b-=v*a
            t+=v/a
        return tuple(((v/self.h+F(1,2))//1)*self.h for v in (q,b,t))

    def anti(self,x,left):
        if x==self.L and left<x:
            q=sum(c*decay(l*x,p)/l for l,r,c,p in self.data)
            return ((q/self.h+F(1,2))//1)*self.h
        return self.ev(x)[2]

    def support(self,j,v):
        """Gap supporting plane. Gradient is exact even at a double zero."""
        x,y=self.x[j:j+2]
        w=y-x
        B=self.q[j]-at(self.defs[j],v)
        R=self.q[j+1]-at(self.defs[j+1],v)
        slope=(R-B)/w
        def K(z):
            return self.ev(z)[0]-B-(z-x)*slope
        a,b=x,y
        h=self.h
        while b-a>h:
            m=(a+b)/2
            s=self.ev(m)[1]-slope
            if abs(s)<=6*h:
                a=b=m
            elif s>0:
                b=m
            else:
                a=m
        m=(a+b)/2
        def edge(out):
            inside=m
            while abs(inside-out)>h:
                u=(inside+out)/2
                if K(u)>0:
                    out=u
                else:
                    inside=u
            return inside
        u=r=m
        if K(m)<-20*h:
            u,r=edge(x),edge(y)
        # sign -1 on (u,r), +1 elsewhere
        right=w/2-(r-u)*(r+u-2*x)/w
        left=w-2*(r-u)-right
        s=(self.anti(x,x)-self.anti(y,x)
           -2*(self.anti(u,x)-self.anti(r,x))
           -left*self.q[j]-right*self.q[j+1]-12*h)
        return combine([(s,self.unit[0]),(left,self.defs[j]),(right,self.defs[j+1])])

    def oracle(self,v):
        check(len(v)==self.d and all(type(t) in (F,int) and 0<=t<=2 for t in v))
        gaps=[self.support(j,v) for j in range(self.d+1)]
        planes=gaps+[max(a,key=lambda row:at(row,v)) for a in self.noise]
        line=combine([(1,a) for a in planes])
        return gaps,line,at(line,v)+self.err

    def output(self,v,bound,mode,calls):
        check(bound>=0 and bound<=self.eta)
        return dict(eps=encode(self.eta+self.loss),poles=[[encode(c),encode(3*l)] for c,l in self.rates],A=encode(self.D/2),
                    N=self.N,cap=encode(self.cap),deficits=[encode(t) for t in v],
                    regret=encode(bound+self.loss),solver=mode,queries=calls)


def lp_try(P,limit=48,certificate=None):
    """Proof by exact nonnegative combinations of lower supports.
    An LP failure or an insufficient bound returns None.
    """
    import numpy as np
    from scipy.optimize import linprog
    d=P.d
    groups=[[] for _ in range(d+1)]+[a[:] for a in P.noise]
    n=len(groups)
    v=[F(0)]*d
    best=None
    scale=1<<min(26,bits(F(1,10**6)/P.eta))
    history=[]
    for it in range(limit):
        history.append(v)
        gaps,_,upper=P.oracle(v)
        if best is None or upper<best:
            best,point=upper,v
        for rows,g in zip(groups,gaps):
            rows.append(g)
        A=[]
        b=[]
        for i,rows in enumerate(groups):
            for row in rows:
                a=list(map(float,row[1:]))+[0.]*n
                a[d+i]=-1.
                A.append(a)
                b.append(float(-scale*row[0]))
        res=linprog([0.]*d+[1.]*n,A_ub=np.array(A),b_ub=b,
                    bounds=[(0,2*scale)]*d+[(None,None)]*n,method="highs",
                    options={"primal_feasibility_tolerance":1e-10,
                             "dual_feasibility_tolerance":1e-10})
        if not res.success:
            return None
        mult=iter(res.ineqlin.marginals)
        dual=[]
        weights=[]
        for rows in groups:
            u=[max(0,round(-float(next(mult))*2**60)) for _ in rows]
            if not sum(u):
                u[0]=1
            weights.append([[j,a] for j,a in enumerate(u) if a])
            den=sum(u)
            dual.extend((F(i,den),r) for i,r in zip(u,rows) if i)
        line=combine(dual)
        lo=line[0]+sum(2*min(0,a) for a in line[1:])
        check(lo<=best)
        if best-lo<=P.eta:
            if certificate is not None:
                certificate.update(points=[[encode(x) for x in row] for row in history],weights=weights)
            return P.output(point,best-lo,"rational LP certificate",it+1)
        v=[max(F(),min(F(2),F(round(float(t)*2**60/scale),2**60))) for t in res.x[:d]]
    return None

def ellipsoid(P):
    """Polynomial fallback, intentionally conservative. No floating point."""
    d=P.d
    theta=P.eta/(64*d*(1+P.D))
    steps=4*d*(d+1)*(bits(d/theta)+1)
    c=[F(1)]*d
    Q=[[F(d*d*(i==j)) for j in range(d)] for i in range(d)]
    alpha=F(1,32*d*(d+1))
    best=None
    for k in range(1,steps+1):
        bad=next((j for j,x in enumerate(c) if x<0 or x>2),None)
        if bad is None:
            _,row,upper=P.oracle(c)
            if best is None or upper<best:
                best,point=upper,c
            g=row[1:]
            lower=row[0]+sum(2*min(0,a) for a in g)
            if best-lower<=P.eta:
                return P.output(point,best-lower,"rational box certificate",k)
        else:
            g=[F()]*d
            g[bad]=F(-1 if c[bad]<0 else 1)
        # The scale may change without changing the central cut.
        h=F(1,1<<(2*k+4*d+24))
        def rnd(x):
            return round(x/h)*h
        w=[dot(r,g) for r in Q]
        q=dot(g,w)
        check(q>0)
        f=F(d*d,d*d-1)
        b=F(2,d+1)/q
        a=(1+alpha)**2
        Q=[[a*(rnd(f*(u-b*w[i]*w[j]))+(d*h if i==j else 0))
             for j,u in enumerate(r)] for i,r in enumerate(Q)]
        # Floor magnitude of each exact centre increment on mesh h/4.
        def move(x,t):
            z=(4*t/(h*(d+1)))**2/q
            m=isqrt(z.numerator//z.denominator)
            return rnd(x-(m if t>=0 else -m)*h/4)
        c=[move(x,t) for x,t in zip(c,w)]
    return P.output(point,P.eta,"ellipsoid volume bound",steps)

def solve(poles,A,eps,use_lp=True):
    P=Problem(poles,A,eps)
    return run(P,use_lp)

def series_term(poles,A,N,use_lp=True):
    """Rational design B_N. Its distance from the optimal tap vector in
    l1 is <= 9/sqrt(7*L)/5**N. Each term is a finite prefix and geometric tails.
    """
    check(type(N)==int and N>=1)
    eps=F(1,7*(3*N+2)*25**N)
    P=Problem(poles,A,eps,N)
    # If no rate was changed the exact spliced and unspliced solutions
    # agree, so we may use the entire error budget on the box problem.
    out=run(P,use_lp)
    out['tap_error']=encode(F(9,isqrt(7*(3*N+2))*5**N))
    return out

def run(P,use_lp):
    if use_lp:
        try:
            out=lp_try(P)
        except (ImportError,ValueError,OverflowError,RuntimeError):
            out=None
        if out is not None:
            return out
    return ellipsoid(P)

def value_bounds(result):
    """Rational scaled minimax interval for a certified solver output.
    Relies on the regret guarantee. For untrusted proposals first verify
    their proof as in tests72.replay with critical=True. Re-evaluates at the specified tolerance.
    """
    from certify import Box
    P=Problem(result['poles'],result['A'],result['eps'],result['N'])
    check(P.cap==parse(result["cap"]))
    v=[parse(x) for x in result['deficits']]
    ub=P.oracle(v)[2]
    C,L=P.C,P.L
    value=Box(P.D/2)
    for l,r,c,p in P.data:
        def dec(t):
            x=decay(t,p+6)
            h=F(1,1<<(p+6))
            return Box(max(F(),x-h),min(F(1),x+h))
        a=c*dec(l*L+r*(C-L)) # b_i/r_i
        u,w=dec(r/4),dec(7*r/4)
        value+=a*(F(1,2)+(1-2*u/(1+dec(3*r/2)))/r
                  -(1-(7*u-w)/6)/2)
    lo=value.l+ub-P.err-P.loss/2-parse(result['regret'])
    hi=value.r+ub+P.loss/2
    return lo,hi

def realize(result,digits=50):
    """Floating illustration. Prefix betas through C and tuples
    (ratio, first U tap, first E tap) repeated from C+2,C+3.
    Use higher precision when rates are very small.
    """
    import mpmath as m
    with m.workdps(digits):
        def num(t):
            v=parse(t)
            return m.mpf(v.numerator)/v.denominator
        N=result['N']
        L,C=3*N+2,3*N+9
        check(parse(result["cap"])==threshold(N))
        cap=num(result["cap"])
        poles=[(num(c),num(z)/3) for c,z in result["poles"]]
        def P(x):
            return m.fsum(c/l*m.exp(-l*min(x,L)-min(l,cap)*max(0,x-L)) for c,l in poles)
        def line(f,x):
            return ((m.mpf('1.75')-x)*f(m.mpf('.25'))+
                    (x-m.mpf('.25'))*f(m.mpf('1.75')))/m.mpf('1.5')
        X=[j for j in range(C+1) if j%3!=1]
        B=[P(0)]+[P(j)-num(v) for j,v in zip(X[1:-1],result['deficits'])]
        B.extend(line(lambda s:P(C+s),x) for x in (0,2))
        slopes=[-1]+[(b-a)/(y-x) for a,b,x,y in zip(B,B[1:],X,X[1:]+[C+2])]
        pref=dict(zip(X,[v-u for u,v in zip(slopes,slopes[1:])]))
        tail=[]
        for c,l in poles:
            r=min(l,cap)
            q=m.exp(-3*r)
            a,b=[line(lambda s:c/l*m.exp(-l*L-r*(C-L+s)),x) for x in (0,2)]
            slope=(b-a)/2
            bridge=q*a-b
            tail.append((q,bridge-slope,q*slope-bridge))
        return pref,tail

if __name__=="__main__":
    import json,sys
    print(json.dumps(solve(*json.loads(sys.argv[1],parse_int=str,parse_float=str)),indent=2))

