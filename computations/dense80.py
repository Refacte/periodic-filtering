"""Certificates on an arbitrary periodic grid. The SciPy LP is optional
proposal generation. Every accepted bound can be checked using exact
fractions, the verifier below and the local outward exponential routine.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from posterior79 import read_bank,check,parse,Box,box,swift,out,norm,bits,wide

def phases(seq):
    a=tuple(sorted(map(parse,seq)))
    check(a and a[0]==0 and a[-1]<1 and len(set(a))==len(a))
    return a

def clip(D):
    d=parse(D)
    check(d>=0)
    return min(d,F(1,8))

def mid(x):return (x.l+x.r)/2

def profile(h,z,u,y,v):
    """Closed moment test and two switches. Includes extremal parabolas."""
    check(h>0)
    d=y-z-h*(u+v)/2
    check((v-u)**2+4*abs(d)<=h*h)
    w=(h+u-v)/2
    if not w:return F(),F()
    m=(h+d/w)/2
    p,q=m-w/2,m+w/2
    check(0<=p<=q<=h and u+h-2*w==v)
    check(z+h*u+h*h/2-(h-p)**2+(h-q)**2==y)
    return p,q

def retract(xs,cycle,D,z,u):
    m=len(xs)-1
    z=[max(-D,min(F(),parse(v))) for v in z]
    u=list(map(parse,u))
    check(len(z)==len(u)==m+(not cycle))
    t=F(1)
    for i in range(m):
        j=(i+1)%len(z);h=xs[i+1]-xs[i]
        q=(u[j]-u[i])**2+4*abs(z[j]-z[i]-h*(u[i]+u[j])/2)
        if q>h*h:t=min(t,h*h/q)
    return tuple(t*v for v in z),tuple(t*v for v in u),t

@dataclass(frozen=True)
class Proposal:
    z: tuple
    u: tuple
    q: tuple

@dataclass
class Checked:
    value: Box
    witness: Proposal
    scale: F
    panel_loss: F
    trial: Box

class Problem:
    def __init__(self,a,D,J,bank=(),B=0,precision=86):
        self.a=phases(a)
        self.D=clip(D)
        check(isinstance(J,int) and J>=2 and J%2==0)
        check(isinstance(B,int) and B>=0 and precision>=16)
        self.J,self.B=J,B
        self.cycle=not B
        self.bank=read_bank(bank) if B else ()
        self.x=[i+t for i in range(B or 1) for t in self.a]+[F(B or 1)]
        self.h=[r-l for l,r in zip(self.x,self.x[1:])]
        self.m=m=len(self.h)
        self.n=m+(not self.cycle)
        self.precision=precision
        self.k=precision+36+bits((m*J+1)*(1+1/min(self.h))*
                    (1+sum(c/l**2 for c,l in self.bank)))
        self.ev=lru_cache(3*m*J+32)(self._ev)
        self.data=[self._data(i) for i in range(m)]

    def _ev(self,x):
        w=[(c*swift(box(l*x),self.k),l) for c,l in self.bank]
        return tuple(sum((c/l**i for c,l in w),Box(0)) for i in range(3))

    def _data(self,i):
        h=self.h[i]
        if self.cycle:return Box(h),Box(h*h/2)
        N,P,_=self.ev(self.x[i]);n,p,_=self.ev(self.x[i+1])
        return N-n,P-p-n*h

    def G(self,i,t):
        h=self.h[i]
        if self.cycle:return Box((h-t)**2/2)
        n,p,_=self.ev(self.x[i+1])
        return self.ev(self.x[i]+t)[1]-p-(h-t)*n

    def area(self,i,l,r):
        h=self.h[i]
        if self.cycle:return Box(((h-l)**3-(h-r)**3)/6)
        n,p,_=self.ev(self.x[i+1]);x=self.x[i]
        return self.ev(x+l)[2]-self.ev(x+r)[2]-(r-l)*(p+(h-(l+r)/2)*n)

    def propose(self):
        """Sparse finite-dimensional LP. Floating solver and its flags carry no proof."""
        import numpy as np
        from scipy.optimize import linprog
        from scipy.sparse import coo_matrix
        n,m,J=self.n,self.m,self.J
        I=[];C=[];V=[]
        c=np.zeros(2*n+m*J)
        def put(i,j,v):
            I.append(i);C.append(j);V.append(float(v))
        for i,h in enumerate(self.h):
            j=(i+1)%n
            W,U=self.data[i]
            c[i]=float(mid(W));c[n+i]=float(mid(U))
            put(2*i,j,1);put(2*i,i,-1);put(2*i,n+i,-h)
            put(2*i+1,n+j,1);put(2*i+1,n+i,-1)
            step=h/J
            for k in range(J):
                idx=2*n+i*J+k;t=k*step
                put(2*i,idx,-step*(h-t-step/2));put(2*i+1,idx,-step)
                c[idx]=float(mid(self.area(i,t,t+step)))
        mat=coo_matrix((V,(I,C)),shape=(2*m,len(c))).tocsr()
        sol=linprog(-c,A_eq=mat,b_eq=np.zeros(2*m),
                   bounds=[(-float(self.D),0)]*n+[(None,None)]*n+[(-1,1)]*(J*m),
                   method='highs',options={'dual_feasibility_tolerance':1e-10,
                   'primal_feasibility_tolerance':1e-10})
        if not sol.success:raise ArithmeticError('unavailable LP proposal')
        def rat(x):return F(float(x))
        q=tuple(-rat(t) for t in sol.eqlin.marginals[1::2])
        q=(q[-1],)+q[:-1] if self.cycle else (F(),)+q[:-1]+(F(),)
        return Proposal(tuple(map(rat,sol.x[:n])),tuple(map(rat,sol.x[n:2*n])),q)

    def verify(self,w):
        n=self.n
        z,u,t=retract(self.x,self.cycle,self.D,w.z,w.u)
        Q=tuple(map(parse,w.q))
        check(len(Q)==n and (self.cycle or Q[0]==Q[-1]==0))
        taps=[Box(0) for i in range(n)]
        trial=upper=Box(0)
        loss=F()
        for i,h in enumerate(self.h):
            j=(i+1)%n
            p,q=profile(h,z[i],u[i],z[j],u[j])
            W,U=self.data[i]
            trial+=W*z[i]+U*u[i]+self.area(i,0,h)-2*self.area(i,p,q)
            slope=(U+Q[j]-Q[i])/h
            taps[i]+=W-slope;taps[j]+=slope
            if self.cycle:
                # K(t) = ((t-center)^2 - discriminant)/2.
                center=h/2+(Q[i]-Q[j])/h
                disc=center**2-2*Q[i]
                upper+=h*(Q[i]+Q[j])/2-h**3/12
                if disc>0:
                    g=1<<self.k
                    r=F(isqrt(int(disc*g*g))+1,g)
                    l0=max(-center,-r);r0=min(h-center,r)
                    if r0>l0:
                        upper+=r**2*(r0-l0)-(r0**3-l0**3)/3
                continue
            L=abs(Q[j]-Q[i])/h+W.r
            step=h/self.J
            for k in range(self.J):
                l=k*step;r=l+step;m=(l+r)/2
                val=self.area(i,l,r)+step*(Q[j]-slope*(h-m))
                upper+=norm(val)
            # Strict convexity limits the number of genuine straddles to two.
            loss+=L*step**2/2
        penalty=self.D*sum(max(0,-v.l) for v in taps)
        check(trial.l<=upper.r+loss+penalty)
        bound=out(Box(max(0,trial.l),upper.r+loss+penalty),self.precision)
        return Checked(bound,Proposal(z,u,Q),t,loss,out(trial,self.precision+4))

    def solve(self):
        if self.cycle and len(set(self.h))==1:
            z=tuple(F() for _ in self.h)
            return self.verify(Proposal(z,z,tuple(3*h*h/32 for h in self.h)))
        if self.cycle and max(self.h)>=F(5,8):
            i=self.h.index(max(self.h))
            a,b=1-self.h[i],self.h[i]
            start=self.a[(i+1)%self.n]
            t=tuple((v-start)%1 for v in self.a)
            z=tuple(v*(v-a)/2 for v in t)
            if min(z)>=-self.D:
                q=b*b/8-F(1,32)
                return self.verify(Proposal(z,tuple(v-a/2 for v in t),tuple(q+y for y in z)))
        if self.cycle and self.n==2:
            a,b=sorted(self.h)
            speed=min(a/2,3*(b-a)/4)
            q=b*b/8-(b+2*speed)**2/32
            v=-speed if self.h[0]==a else speed
            return self.verify(Proposal((F(),F()),(v,-v),(q,q)))
        return self.verify(self.propose())

def periodic_integral(a,w,B,k):
    """Exactly one period of the checked witness repeated forever."""
    A=phases(a)
    check(len(w.u)==len(w.z)==len(A))
    total=Box(0)
    for c,l in B:
        @lru_cache(None)
        def exp(t):return swift(box(l*t),k)
        value=Box(0)
        for i,x in enumerate(A):
            j=(i+1)%len(A);h=(A[j] if j else F(1))-x
            z,u=w.z[i],w.u[i];y,v=w.z[j],w.u[j]
            p,q=profile(h,z,u,y,v)
            value+=(z+u/l)*exp(x)-(y+v/l)*exp(x+h)
            value+=(exp(x)-exp(x+h)-2*exp(x+p)+2*exp(x+q))/l**2
        total+=c*value/(1-exp(F(1)))
    return total

def enclosure(a,D,bank,J=32,B=0,precision=86,witnesses=None):
    """Shifted full-radius enclosure. B=0 means a pure periodic approximation.
    B>=2 attaches a separate prefix. Returns result and reproducible proposals.
    """
    a=phases(a);bank=read_bank(bank)
    check(B==0 or (isinstance(B,int) and B>=2))
    k=precision+48+bits(len(a)*(1+sum(c/l**3 for c,l in bank))+1/min(l for c,l in bank)**3)
    M=Problem(a,D,J,precision=precision)
    def run(obj,i):
        return obj.solve() if witnesses is None else obj.verify(witnesses[i])
    m=run(M,0)
    trial=periodic_integral(a,m.witness,bank,k)
    # The gapwise rest profile is always available as an independent lower bound.
    zero=tuple(F() for _ in a)
    rest=periodic_integral(a,Proposal(zero,zero,zero),bank,k)
    def N(x):
        return sum((c*swift(box(l*x),k) for c,l in bank),Box(0))
    delta=(N(B)-N(B+1)).r
    lo=max(F(),rest.l,trial.l)
    h=max(M.h)
    upper=h*h/8
    if B:
        P=Problem(a,D,J,bank,B,precision)
        p=run(P,1)
        weight=N(B)
        peak=sum((c*l*swift(box(l*B/2),k) for c,l in bank),Box(0))
        cost=(swift(box(F(B,3)),k).r+min(N(F(B,2)).r,3*peak.r))/4
        # Covers slow and fast mass on either side of the join.
        lo=max(lo,p.value.l-F(3,8)*N(B-1).r,
               p.value.l+weight.l*m.value.l-3*delta/8-cost)
        upper=min(upper,p.value.r+weight.r*h*h/8,
                  p.value.r+weight.r*m.value.r+21*delta/16)
        return out(Box(lo,upper),precision),[m,p]
    upper=min(upper,m.value.r+21*delta/16)
    return out(Box(lo,upper),precision),[m]

def baseline(a,D,bank,precision=86):
    """Universal shape comparison. Returns the full enclosure, the first
    modified rest trial and tilted trials indexed by their left endpoint."""
    A=phases(a);bank=read_bank(bank)
    D=parse(D)
    check(D>=0 and precision>=16)
    gaps=[(x,y-x) for x,y in zip(A,A[1:]+(F(1),))]
    k=precision+48+bits(len(A)*(1+1/min(t for _,t in gaps))*
          (1+sum(c/l**3 for c,l in bank))+1/min(l for c,l in bank)**3)
    tilt={x:Box(0) for x,h in gaps if 0<x<h}
    rest=Box(0);envelope=Box(0)
    for c,l in bank:
        @lru_cache(None)
        def E(x):return swift(box(x),k)
        den=1-E(l)
        for x,h in gaps:
            z=l*h
            t=E(z/4)
            L=(1-E(z))*(1-t)*(1-t)/(1+t*t)
            U=z*(1+E(z))/2-(1-E(z))
            J=2*z/5-F(24,25)-E(z)+F(49,25)*E(5*z/7)
            rest+=c*E(l*x)*L/(l*l*den)
            envelope+=c*E(l*x)*U/(l*l*den)
            if not x:rest+=c*(J-L)/(l*l)
            if x in tilt:
                w=min(D/x,h/2)
                tilt[x]+=4*w*c/5*((1-E(l*x))/l-x+5*E(l*x)*J/(2*h*l*l))
    low=max(F(),rest.l,*(v.l for v in tilt.values()))
    best=max([rest.r]+[v.r for v in tilt.values()])
    upper=min(envelope.r,(5 if D else F(13,4))*best)
    return out(Box(low,upper),precision),out(rest,precision),{x:out(v,precision) for x,v in tilt.items()}

