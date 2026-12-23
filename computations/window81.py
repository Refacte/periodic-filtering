"""Synthesis of a recent window and one repeated window per pole.
Risk bounds exclude additive D/2. The exact taps use rational Q and
symbolic exponential moments. Interval endpoints are NOT substitute taps.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from dense80 import (Problem,Proposal,check,phases,parse,read_bank,swift,box,
                     Box,norm,bits,out,wide,profile,retract,periodic_integral)

@dataclass
class Window:
    primal:F
    upper:F
    witness:Proposal
    taps:tuple
    scale:F
    panels:int

@dataclass
class Design:
    radius:Box
    recent:Window
    tails:tuple
    factors:tuple
    mean:object
    parts:dict
    def witnesses(self):
        return [self.recent.witness,*[s.witness for s in self.tails],self.mean.witness]
    def excess(self):
        check(self.radius.l>0)
        return self.radius.r/self.radius.l-1

def partition(obj,i,J):
    """Limit the G integral on first-period panels by local mass / J^2 with slack."""
    h=obj.h[i]
    if obj.x[i]>=1:return [k*h/J for k in range(J+1)]
    area=lambda l,r:obj.area(i,l,r)
    slack=F(1,1<<obj.precision)/len(obj.a)
    budget=max(F(),area(0,h).r)+slack
    nodes=[F()]
    for j in range(J):
        end=(j+1)*h/J
        while True:
            a=nodes[-1]
            if J*J*area(a,end).r<=budget:
                nodes.append(end)
                break
            l,r=a,end
            for _ in range(2*obj.k+32):
                t=(l+r)/2
                val=area(a,t)*J**2
                if val.r<=budget and val.l>=budget/4:break
                if val.r>budget:r=t
                else:l=t
            else:raise ArithmeticError('unresolved cut')
            nodes.append(t)
            check(len(nodes)<=J+4*J*J+1)
    return nodes

def propose(o,panels,ends=(F(),F())):
    """Untrusted floating LP with normalized local objective."""
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.optimize import linprog
    m,n=o.m,o.n
    mid=lambda v:(v.l+v.r)/2
    mass=sum(mid(v[0]) for v in o.data)
    check(mass>0)
    I=[];C=[];V=[]
    cost=np.zeros(2*n+sum(len(t)-1 for t in panels))
    def put(i,j,x):
        I.append(i);C.append(j);V.append(float(x))
    k=2*n
    for i,h in enumerate(o.h):
        W,U=o.data[i]
        cost[i]=float(mid(W)/mass);cost[n+i]=float(mid(U)/mass)
        put(2*i,i+1,1);put(2*i,i,-1);put(2*i,n+i,-h)
        put(2*i+1,n+i+1,1);put(2*i+1,n+i,-1)
        for l,r in zip(panels[i],panels[i][1:]):
            put(2*i,k,-(r-l)*(h-(l+r)/2));put(2*i+1,k,l-r)
            cost[k]=float(mid(o.area(i,l,r))/mass);k+=1
    cost[n]-=float(ends[0]/mass)
    cost[2*n-1]+=float(ends[1]/mass)
    mat=coo_matrix((V,(I,C)),shape=(2*m,k)).tocsr()
    sol=linprog(-cost,A_eq=mat,b_eq=np.zeros(2*m),
                bounds=[(-float(o.D),0)]*n+[(None,None)]*n+[(-1,1)]*(k-2*n),
                method='highs',options={'dual_feasibility_tolerance':1e-10,
                'primal_feasibility_tolerance':1e-10})
    if not sol.success:raise ArithmeticError('floating proposal failed')
    rat=lambda x:F(float(x))
    Q=(F(),)+tuple(-rat(x)*mass for x in sol.eqlin.marginals[1:-1:2])+(F(),)
    return Proposal(tuple(map(rat,sol.x[:n])),tuple(map(rat,sol.x[n:2*n])),Q)

def window(o,D,w,depth=8,count=0,ends=None):
    """Check arbitrary finite proposals, with a dyadic absolute-kernel upper integral."""
    check(isinstance(depth,int) and 0<=depth<=40 and D>=o.D and not o.cycle)
    z,u,tau=retract(o.x,False,o.D,w.z,w.u)
    Q=tuple(map(parse,w.q))
    check(len(Q)==o.n and Q[0]==Q[-1]==0)
    pureQ=Q
    if ends is not None: Q=(ends[0],)+Q[1:-1]+(ends[1],)
    beta=[Box(0) for _ in range(o.n)]
    lo=Box(0);gap=F()
    for i,h in enumerate(o.h):
        p,q=profile(h,z[i],u[i],z[i+1],u[i+1])
        W,U=o.data[i]
        lo+=W*z[i]+U*u[i]+o.area(i,0,h)-2*o.area(i,p,q)
        A=(U+Q[i+1]-Q[i])/h
        beta[i]+=W-A;beta[i+1]+=A
        def val(x):return o.G(i,x)-A*(h-x)+Q[i+1]
        def upper(l,r,left,right,d):
            s=r-l
            def area():return o.area(i,l,r)+s*(Q[i+1]-A*(h-(l+r)/2))
            if left.r<=0 and right.r<=0:return -area().l
            if min(left.l,right.l)>=0:
                dl=A-o.ev(o.x[i]+l)[0]+o.ev(o.x[i]+h)[0]
                dr=A-o.ev(o.x[i]+r)[0]+o.ev(o.x[i]+h)[0]
                if left.l+dl.l*s>=0 or right.l-dr.r*s>=0:return area().r
            # Integral of |K| = 2 integral K+ minus signed integral.
            # K+ is bounded above by the secant of the endpoint positive parts.
            if not d:return s*(max(0,left.r)+max(0,right.r))-area().l
            mid=(l+r)/2;v=val(mid)
            return upper(l,mid,left,v,d-1)+upper(mid,r,v,right,d-1)
        gap+=upper(F(),h,box(Q[i]),box(Q[i+1]),depth)
    hi=gap+D*sum(max(0,-v.l) for v in beta)
    # With nonzero end prices only the global sum is a risk bound.
    check(hi>=0 and (ends is not None or hi>=lo.l))
    mass=sum((d[0] for d in o.data),Box(0))
    moment=sum((a*W+U for a,(W,U) in zip(o.x,o.data)),Box(0))
    for v in [sum(beta)-mass,sum(x*t for x,t in zip(o.x,beta))-moment-Q[-1]+Q[0]]:
        check(v.l<=0<=v.r)
    return Window(max(0,lo.l),hi,Proposal(z,u,pureQ),tuple(beta),tau,count)

def design(a,D,bank,B=12,J=12,precision=74,depth=8,graded=False,witnesses=None,coupled=False):
    """Shifted lower bound for optimum, upper bound on actual rule risk.
    The 39/B comparison applies to optimal independent solves for B>=12.
    Coupled rules require measured bounds. Their primal trajectories still
    give lower bounds on the unrestricted separate window optima.
    Rechecks the primal and dual witnesses without assuming optimality.
    """
    a=phases(a);D=parse(D);bank=read_bank(bank)
    check(D>=0 and isinstance(B,int) and B>=2)
    check(isinstance(precision,int) and precision>=32)
    if witnesses is not None:check(len(witnesses)==len(bank)+2)
    work=precision+32+bits(1+1/min(l for c,l in bank))
    @lru_cache(None)
    def E(x):return swift(box(x),k)
    k=work+36+bits(1+len(a)+sum(c/l**3 for c,l in bank)+sum(c*l for c,l in bank))
    cycle=Problem(a,D,J,precision=work)
    mean=cycle.solve() if witnesses is None else cycle.verify(witnesses[-1])
    factors=tuple(E(l*B) for c,l in bank)
    check(coupled in (False,True,'cycle'))
    boundaries=[None]*(1+len(bank))
    if coupled:
        # Choose a reference price from the cyclic program and force
        # the kernel to match exactly at every block boundary.
        q=mean.witness.q[0]
        starts=[q*l for c,l in bank]
        boundaries[0]=(Box(0),sum(c*r*s for (c,l),r,s in zip(bank,factors,starts)))
        for j,(s,r) in enumerate(zip(starts,factors)):
            boundaries[j+1]=(Box(s),s*r)
    def solve(b,j):
        o=Problem(a,D,J,b,B,work)
        count=0
        if witnesses is None and coupled=='cycle':
            # Repeat the one-period witness and scale dual heights by period.
            z=mean.witness.z*B+(mean.witness.z[0],)
            u=mean.witness.u*B+(mean.witness.u[0],)
            def price(i):
                j,s=divmod(i,len(a))
                value=sum(c*l*E(l*j) for c,l in b)*mean.witness.q[s]
                return (value.l+value.r)/2
            w=Proposal(z,u,(F(),)+tuple(price(i) for i in range(1,o.n-1))+(F(),))
        elif witnesses is None:
            cuts=[partition(o,i,J) if graded else [k*h/J for k in range(J+1)]
                  for i,h in enumerate(o.h)]
            count=sum(len(v)-1 for v in cuts)
            ends=(F(),F()) if boundaries[j] is None else tuple((x.l+x.r)/2 for x in boundaries[j])
            w=propose(o,cuts,ends)
        else:w=witnesses[j]
        return window(o,D,w,depth,count,boundaries[j])
    recent=solve(bank,0)
    tails=tuple(solve(((F(1),l),),i+1) for i,(c,l) in enumerate(bank))
    def rho(t):return sum((c*l*E(l*t) for c,l in bank),Box(0))
    def N(t):return sum((c*E(l*t) for c,l in bank),Box(0))
    weight=tuple(c*r/(1-r) for (c,l),r in zip(bank,factors))
    hi=recent.upper+sum(d.r*v.upper for d,v in zip(weight,tails))
    exactlow=recent.primal+sum(d.l*v.primal for d,v in zip(weight,tails))
    envelope=sum(h**3 for h in cycle.h)/12
    alpha=F(2,3)
    def w(j):
        r=min(F(1),((E(alpha*(B-1-j))+E(alpha*(B-1+j)))/(1+E(2*alpha*(B-1)))).r)
        return r*(2-r)
    d=w(0)
    cost=envelope*(sum(w(j)*rho(j).r for j in range(1,B))+4*rho(B).r)
    seam=(1-d)*recent.primal+N(B).l*mean.value.l-cost
    cyclelow=periodic_integral(a,mean.witness,bank,k).l
    parts={'taper':seam,'cycle':cyclelow,'zero':F()}
    if B>=12:parts['ratio']=exactlow*B/(B+39)
    check(max(parts.values())<=hi)
    return Design(out(Box(max(parts.values()),hi),precision),recent,tails,factors,mean,parts)

@dataclass
class RationalRule:
    B:int
    xs:tuple
    now:tuple
    sections:tuple
    radius:Box
    rounding:F
    def moments(self):
        mass=sum(self.now)
        moment=sum(x*b for x,b in zip(self.xs,self.now))
        for q,v in self.sections:
            mass+=sum(v)*q/(1-q)
            moment+=sum(x*b for x,b in zip(self.xs,v))*q/(1-q)+self.B*sum(v)*q/(1-q)**2
        return mass,moment
    def step(self,samples,delay):
        """Current local sample vector and section states B periods earlier.
        Assumes consistent, steady history. No guarantee for zero initialization.
        """
        check(len(samples)==len(self.xs) and len(delay)==len(self.sections))
        def dot(coeff):return sum(x*t for x,t in zip(samples,coeff))
        states=tuple(dot(v)+old*q for (q,v),old in zip(self.sections,delay))
        return dot(self.now)+sum(q*old for (q,v),old in zip(self.sections,delay)),states

def synthesize(a,D,bank,B=12,J=12,precision=100,depth=8,graded=False,witnesses=None,coupled=False):
    """Generate a rational filter, enforcing both moments of the whole rule."""
    a=phases(a);bank=read_bank(bank);D=parse(D)
    res=design(a,D,bank,B,J,precision,depth,graded,witnesses,coupled)
    xs=tuple(F(i)+t for i in range(B) for t in a)+(F(B),)
    scale=1<<precision
    def rnd(v):return F(round(scale*(v.l+v.r)/2),scale)
    def error(v,t):return max(abs(v.l-t),abs(v.r-t))
    now=list(map(rnd,res.recent.taps));sections=[];cost=F()
    for (c,l),section,r in zip(bank,res.tails,res.factors):
        q=min(1-F(1,scale),max(F(),rnd(r)))
        t=max(q,r.r)
        check(0<=t<1)
        d=1-t
        group=[]
        for x,v in zip(xs,section.taps):
            a0=(D+x*x)/2
            f=a0*t/d+x*B*t/d**2+F(B**2,2)*t*(1+t)/d**3
            df=a0/d**2+x*B*(1+t)/d**3+F(B**2,2)*(1+4*t+t*t)/d**4
            b=rnd(c*v)
            cost+=error(c*v,b)*f+abs(b)*error(r,q)*df
            group.append(b)
        sections.append((q,tuple(group)))
    mu=sum(c/l for c,l in bank)
    rule=RationalRule(B,xs,now,tuple(sections),res.radius,0)
    mass,moment=rule.moments()
    now[0]+=1-mass-(mu-moment)
    now[xs.index(F(1))]+=mu-moment
    check(rule.moments()==(1,mu))
    cost+=sum(error(v,b)*(D+x*x)/2 for x,v,b in zip(xs,res.recent.taps,now))
    rule.now=tuple(now)
    rule.rounding=cost
    rule.radius=out(Box(res.radius.l,res.radius.r+cost),precision)
    return rule,res
