'''One-period recursion with overlapping, smoothly weighted targets.
The LP only proposes witnesses. Exact rationals and exponential enclosures
give a posteriori bounds. Initial states assume steady history.
'''
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from bisect import bisect_right
from window81 import (Problem,phases,parse,check,read_bank,bits,box,Box,swift,
                      propose,window,out,periodic_integral)

def ramp(x,s,k):
    # Global-power coefficients on the physical gap starting at x.
    if x<s:return [F(0)]*6
    if x>=s+k:return [F(1)]+[F(0)]*5
    return [sum(F(a*comb(n,i)*(-s)**(n-i),k**n)
                for a,n in ((10,3),(-15,4),(6,5)) if n>=i) for i in range(6)]

class Tapered:
    def __init__(self,a,D,bank,k,tail,precision):
        self.D=min(D,F(1,8))
        self.cycle=False
        s=4*k
        self.x=[F(j)+x for j in range(s if tail else 0,5*k+int(tail))
                for x in a]+[F(5*k+int(tail))]
        self.n=len(self.x)
        self.m=self.n-1
        self.h=[x-y for x,y in zip(self.x[1:],self.x)]
        self.bank=bank
        self.polys=[]
        for x in self.x[:-1]:
            q=ramp(x,s,k)
            if tail:P=[v-w for v,w in zip(q,ramp(x,s+1,k))]
            else:P=[1-q[0]]+[-t for t in q[1:]]
            self.polys.append(P)
        @lru_cache(None)
        def moment(i,t):
            # Integral t..infinity of u^a times the gap's polynomial extension
            # times the exponential density. Differences give definite integrals.
            P=self.polys[i]
            total=[Box(0) for j in range(3)]
            for c,l in bank:
                e=c*swift(box(l*t),precision)
                J=[F(1)]
                for j in range(1,8):J.append(t**j+j*J[-1]/l)
                for j in range(3):
                    total[j]+=e*sum(v*J[d+j] for d,v in enumerate(P))
            return tuple(total)
        self.moment=moment
        self.data=[]
        for i,x in enumerate(self.x[:-1]):
            W,M,_=self.suffix(i,x)
            self.data.append((W,M-x*W))
        self.rem=[Box(0)]
        for W,U in self.data[::-1]:self.rem.append(self.rem[-1]+W)
        self.rem.reverse()
    def suffix(self,i,t):
        return tuple(u-v for u,v in zip(self.moment(i,t),self.moment(i,self.x[i+1])))
    def ev(self,t):
        i=bisect_right(self.x,t)-1
        return (self.rem[i] if self.x[i]==t else self.suffix(i,t)[0]+self.rem[i+1],)
    def G(self,i,t):
        x=self.x[i]+t
        W,M,_=self.suffix(i,x)
        return M-x*W
    def area(self,i,l,r):
        def H(t):
            x=self.x[i]+t
            W,M,V=self.suffix(i,x)
            return (V-2*x*M+x*x*W)/2
        return H(l)-H(r)

@dataclass
class Stream:
    now:tuple
    sections:tuple
    radius:Box
    rounding:F
    def moments(self):
        m=sum(v for x,v in self.now)
        u=sum(v*x for x,v in self.now)
        for q,vs in self.sections:
            for x,v in vs:
                m+=v/(1-q)
                u+=v*(x/(1-q)+q/(1-q)**2)
        return m,u
    def step(self,signal,previous):
        # signal(x) is the observed value at lag x.
        check(len(previous)==len(self.sections))
        def apply(vs):return sum(v*signal(x) for x,v in vs)
        states=tuple(q*y+apply(vs) for (q,vs),y in zip(self.sections,previous))
        return apply(self.now)+sum(states),states

def design(a,D,bank,k=3,J=12,precision=135,depth=7,witnesses=None):
    a=phases(a);D=parse(D);bank=read_bank(bank)
    check(D>=0 and isinstance(k,int) and k>=1 and isinstance(precision,int) and precision>=50)
    if witnesses is not None:check(len(witnesses)==len(bank)+2)
    guard=precision+80+bits((len(a)+1)*(k+1)**8*
              (1+sum(c/l**12 + 1/l**12 for c,l in bank)))
    cycle=Problem(a,D,J,precision=guard)
    mean=cycle.solve() if witnesses is None else cycle.verify(witnesses[-1])
    low=periodic_integral(a,mean.witness,bank,guard).l
    certs=[];sections=[];cost=F();mu=sum(c/l for c,l in bank)
    mass=Box(0);first=Box(0);hi=F();scale=1<<precision
    def rnd(v):return F(round(scale*(v.l+v.r)/2),scale)
    def err(v,q):return max(abs(v.l-q),abs(v.r-q))
    for j,b in enumerate([bank]+[((F(1),l),) for c,l in bank]):
        o=Tapered(a,D,b,k,j>0,guard)
        if witnesses is None:
            w=propose(o,[[i*h/J for i in range(J+1)] for h in o.h])
        else:w=witnesses[j]
        v=window(o,D,w,depth)
        certs.append(v.witness)
        W=sum(v.taps);U=sum(x*z for x,z in zip(o.x,v.taps))
        if not j:
            now={x:rnd(z) for x,z in zip(o.x,v.taps)}
            hi+=v.upper;mass+=W;first+=U
            raw=dict(zip(o.x,v.taps))
            continue
        c,l=bank[j-1];r=swift(box(l),guard)
        check(r.r<1)
        mass+=c*W/(1-r);first+=c*(U/(1-r)+W*r/((1-r)*(1-r)))
        hi+=c*v.upper/(1-r.r)
        q=min(1-F(1,scale),max(F(0),rnd(r)))
        t=max(q,r.r);d=1-t
        taps=[]
        for x,z in zip(o.x,v.taps):
            val=rnd(c*z)
            taps.append((x,val))
            a0=(D+x*x)/2
            # Sum over all j>=0, lag x+j, and its derivative.
            f=a0/d+x*t/d**2+t*(1+t)/(2*d**3)
            df=a0/d**2+x*(1+t)/d**3+(1+4*t+t*t)/(2*d**4)
            cost+=err(c*z,val)*f+err(r,q)*abs(val)*df
        sections.append((q,tuple(taps)))
    check(mass.l<=1<=mass.r and first.l<=mu<=first.r)
    rule=Stream(tuple(now.items()),tuple(sections),None,F())
    m,u=rule.moments()
    now[0]+=1-m-(mu-u);now[1]+=mu-u
    rule.now=tuple(now.items())
    check(rule.moments()==(1,mu))
    cost+=sum(err(raw[x],v)*(D+x*x)/2 for x,v in rule.now)
    check(hi>=low)
    rule.rounding=cost
    rule.radius=out(Box(max(0,low),hi+cost),precision)
    return rule,certs+[mean.witness]
