"""Certified periodic startup. Period 1, lag phases including 0.
Inputs (weight,dimensionless rate), D=2A, epsilon. Use exact rationals.
Uniform width one. The dimension bound in BS can exceed
physical memory. Set max_heights=None only for a theoretical resource model.
The default limit raises an exception before allocating large arrays."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from types import SimpleNamespace
from inverse76 import Finite, Inverse, wide, swift
from history75 import check, bits, Box, box, parse
import critical73 as c
from bulk78 import Slow,cap,mid,widen,decay

def grid(a,n):
    return [i+x for i in range(n) for x in a]+[F(n)]

def distances(a,H,D):
    base=min(H,isqrt(int(2*D)))
    s={j-x for j in range(max(1,base-1),min(H,base+2)+1) for x in a}
    costs={x:x/2+D/x for x in s}
    v=min(costs.values())
    return sorted(x for x in s if costs[x]==v)

class Mesh(Finite):
    """Finite or truncated-target objective in the same height coordinates."""
    def __init__(self,B,D,xs,e,prefix=False,prices=None):
        self.B=B
        self.x=list(map(F,xs))
        H=self.x[-1]
        g=min(y-x for x,y in zip(self.x,self.x[1:]))
        mu=sum(w/l for w,l in B)
        t=sum(w/l**2 for w,l in B)
        j=D*(1+2*mu/H)/2+t+H*mu/2
        # A maximum principle also gives 8 mu on the uniform finite grid.
        U=self.U=4*(6+t+j)/g+mu+1
        d=self.d=len(xs)-2
        check(d>=1 and H>=2 and 0<g<=1 and 0<e<=1)
        self.eta=e/2
        self.D=U*(1+H+4*D/g)
        Z=1+H+U/g+D/g
        self.p=p=bits(65536*(d+2)*Z**3/self.eta)+4
        self.h=h=F(1,1<<p)
        self.err=self.eta/16
        self.prec=p+bits(1+mu+t)+6
        self.ev=lru_cache(maxsize=8192)(self._ev)
        self.zero=(F(),)*(d+1)
        self.const=lambda x:(x,)+self.zero[1:]
        last,slope=F(),F()
        self.shift=F()
        self.tail=self.ev(H)[2]
        if prefix:
            # Translate the truncated-target line by its omitted affine part.
            last,slope,_=self.ev(H)
            if prices is not None:
                m,d0=prices
                last-=d0
                slope+=m
            self.tail=F()
            self.shift=h*(H+3*D/g)
        self.nodes=nodes=[self.const(mu)]+[(-U,)+tuple(U*(i==j) for i in range(d))
                      for j in range(d)]+[self.const(last)]
        slopes=[self.const(F(-1))]
        for i in range(d+1):
            a=1/(self.x[i+1]-self.x[i])
            slopes.append(c.combine([(a,nodes[i+1]),(-a,nodes[i])]))
        slopes.append(self.const(slope))
        self.noise=[[self.zero,c.combine([(D,u),(-D,v)])] for u,v in zip(slopes,slopes[1:])]

    def solve(self,lp=True):
        if self.d==1:
            # Every discarded half keeps its own certified lower bound.
            best=discard=None
            l,r=F(),F(2)
            for _ in range(4+bits(8*(1+self.D)/self.eta)):
                x=(l+r)/2
                _,q,v=self.oracle([x])
                low=q[0]+min(q[1]*l,q[1]*r)
                best=v if best is None else min(best,v)
                bound=low if discard is None else min(low,discard)
                if best-bound<=self.eta:
                    val=Box(bound,best)
                    break
                discard=v-self.err if discard is None else min(discard,v-self.err)
                if q[1]>0:r=x
                else:l=x
            else:raise ArithmeticError('one-dimensional cut')
        else:val=c.run(self,lp)
        check(wide(val)+2*self.shift<=2*self.eta)
        return Box(val.l-self.shift,val.r+self.shift)

class Periodic:
    def __init__(self,phases,bank,D,epsilon,width=1,lp=True,max_heights=512):
        a=self.a=tuple(sorted(map(parse,phases)))
        self.B=tuple((parse(w),parse(l)) for w,l in bank)
        check(a and a[0]==0 and a[-1]<1 and len(set(a))==len(a))
        check(sum(w for w,l in self.B)==1 and all(w>0 and l>0 for w,l in self.B))
        self.D,self.eps=parse(D),parse(epsilon)
        check(self.D>=0 and self.eps>0 and width in (1,2))
        self.m=max(y-x for x,y in zip(a,a[1:]+(F(1),)))
        self.mu=sum(w/l for w,l in self.B)
        self.T0=sum(w/l**2 for w,l in self.B)
        self.C=9+self.D+1/min(l for w,l in self.B)
        self.width,self.lp=width,lp
        self.trace=[]
        self.limit=max_heights
        self.prec=64+bits((1+self.C+self.mu+self.T0)**3*(1+1/self.eps))
        self.ev=lru_cache(maxsize=4096)(self._ev)

    def _ev(self,x,k,p):
        return sum((w/l**k*swift(box(l*x),p) for w,l in self.B),Box(0))

    def damp(self,z,p):
        return sum((w*(2*swift(box(l*z),p) if l<=F(1,32)
                      else 2*swift(box(F(z,64)),p)) for w,l in self.B),Box(0))

    def coarse(self,H,p):
        check(H>=2)
        s=distances(self.a,H,self.D)[0]
        return (self.ev(H,2,p)+(s/2+self.D/s)*self.ev(H,1,p)+
                F(3,8)*self.ev(H-1,0,p)).r

    def scalar(self,H,b,e):
        # Inverse.locate only uses B, D, mu, T0, L, cut, cap, eta.
        # No pole is modified. The suffix starts at b+2.
        q=SimpleNamespace(B=self.B,D=self.D,mu=self.mu,T0=self.T0,
                          L=0,cut=b+2,cap=max(l for w,l in self.B),eta=e)
        return Inverse.locate(q,H)

    def decide(self,H):
        d=self.width
        check(H>d)
        p=self.prec
        if self.coarse(H,p)<self.eps:return True,'coarse'
        a=self.a
        while True:
            P=self.ev(H,1,p)
            if P.l>0 and P.r<=2*P.l:break
            p*=2
        delta=1-self.m
        small=bool(0<delta<=F(1,16) and self.D<=delta/4)
        if d==2 or small:gamma=F(1,8)
        elif self.m<1:gamma=min(F(1,8),(1-self.m)/4)
        else:gamma=P.l/(32*self.mu)
        e=min(F(1,8),gamma*P.l/256)
        p=max(p,64+bits((1+self.T0+self.mu+self.D)/e))
        # Cheap direct success or failure comparison.
        prev=H-d
        lb=(self.ev(prev,2,p)-self.ev(prev,0,p)/8-2*self.damp(prev,p)).l
        if lb>self.eps:return False,'rest'
        xi=F(1,2048)
        b=4
        # If the tail is already absolutely small relative to P(H),
        # the prefix comparison suffices for a short record.
        while True:
            n=self.ev(b-2,0,p)
            if b+102>=H and n.r<=gamma*P.l/16:break
            if (n+self.damp(b,p)).r<=xi*max(P.l,self.ev(b,1,p).l):break
            b*=2
        if H>b+102:
            if self.D<=F(1,4):
                upper=(self.ev(H,2,p)+F(4,5)*self.ev(H,1,p)).r
                lower=(self.ev(H,2,p)+F(9,10)*self.ev(H,1,p)).l
                check(upper<lower)
                return upper<self.eps,'small'
            fast=self.scalar(H,b,e)
            if fast is not None:
                J,Q=fast
                upper=(J+Q/4).r
                lower=(J+Q/2).l
                check(upper<lower)
                return upper<self.eps,'scalar'
        n=self.ev(b-2,0,p).r
        G=gamma*P.l
        self.capacity((min(H,b+102)+1)*len(a)+3)
        xs=sorted(set(grid(a,min(H,b+102)))|{F(H)}|
                  {H-s for s in distances(a,H,self.D)})
        # grid(a,b+102) ends at its integer endpoint.
        # BB with the actual first positive sample. Both contacts are retained.
        if H<=self.mu and 2*self.D>=H*(H-xs[1]):
            u=Box(self.T0-H*self.mu/2+self.D*(self.mu/H-1))
        else:
            u=Mesh(self.B,self.D,xs,e).solve(self.lp)
        v,tag=self.full_cost(b,G,p,e,d==1 and not small and delta<=F(1,16))
        upper=u.r-v.l
        lower=u.l-v.r+G
        check(upper<lower)
        return upper<self.eps,('prefix' if H>b+102 else 'finite')+'-'+tag

    def run(self):
        l,r=1,2
        while self.coarse(r,self.prec)>=self.eps:r*=2
        d=self.width
        while r-l>d:
            H=(l+r+d)//2
            ok,route=self.decide(H)
            self.trace.append((H,route,ok))
            if ok:r=H
            else:l=H-d+1
        return l,r


    def capacity(self,n):
        if self.limit is not None and n>self.limit:
            raise MemoryError("planned prefix needs up to "+str(n)+
                              " nodes, above configured max_heights")

    def full_cost(self,b,G,p,e,hard):
        """BK or BS. Caller has certified the BG gain and the BK bound at b."""
        if G>=1:return Box(0,F(1,8)),'interpolation'
        n=self.ev(b-2,0,p).r
        if hard and n>G/16:
            return self.priced(b,G,p,e)
        while n>G/16:
            b*=2
            n=self.ev(b-2,0,p).r
        self.capacity(b*len(self.a)+1)
        val=Mesh(self.B,min(self.D,F(1,8)),grid(self.a,b),e,True).solve(self.lp)
        return widen(val,n),'ordinary'

    def anchor(self):
        return max(x for x,y in zip(self.a,self.a[1:]+(F(1),)) if y-x==self.m)

    def value_j(self,j,slow,e):
        """BQ price and tail. Round the functional BEFORE translating the line."""
        x=F(j)+self.anchor()
        self.capacity((j+1)*len(self.a)+1)
        xs=[t for t in grid(self.a,j+1) if t<=x]
        prec=bits(128/e)+2
        m,d,S=slow.price_and_tail(x,prec)
        # Zero is feasible. The direct interpolation and jet bound may suffice.
        short=(1-self.ev(x,0,prec+10).l)/8+2*max(abs(d.r),abs(d.l))+max(abs(m.r),abs(m.l))/4
        if short+wide(S)<=2*e:return Box(S.l,S.r+short)
        F0=Mesh(self.B,min(self.D,F(1,8)),xs,e,True,(mid(m),mid(d)))
        v=F0.solve(self.lp)
        ans=widen(v+S,2*wide(m)+wide(d))
        check(wide(ans)<=2*e)
        return ans

    def priced(self,b,G,p,e):
        delta=1-self.m
        check(delta<=F(1,16) and min(self.D,F(1,8))>=delta/4)
        slow=[(a,l) for a,l in self.B if l<=cap]
        fast=[(a,l) for a,l in self.B if l>cap]
        C=2**26
        eta=min(F(1),G)/2**50
        j0=max(b+4096,2*bits(1/eta)*2**25)
        j=j0+2*(C+1)*bits(192/min(F(1),G))
        if slow:
            t=Slow(slow)
            # Optional zero-velocity quadrature for a wholly slow bank.
            if not fast:
                err=200*max(l for a,l in slow)+delta/16
                if err<=G/16:
                    z=Box(0)
                    for a,l in slow:
                        single=Slow([(a,l)])
                        z+=single.area(F(),F(),F(),p)/(1-decay(l,p+single.guard))
                    if wide(z)<=G/32:return widen(z,err),'zero-velocity'
            # A direct test of the large-defect bound before the worst-case solve.
            a0=self.anchor()
            for h in (4,8,16,32,64,128):
                x=h+a0
                fs=sum((a*l*decay(l*x,p) for a,l in slow),Box(0))
                nf=sum((a*decay(l*x/2,p) for a,l in fast),Box(0))
                # Damping prior to x costs at most twice the fast weighted mass.
                damp=sum((a*(decay(x/32,p)+decay(l*x/2,p))
                          for a,l in fast),Box(0))
                err=(37*fs+2*damp+nf+delta*self.ev(x,0,p)).r
                if err<G/16:
                    v=self.value_j(h,t,e)
                    return widen(v,err),'direct-price'
            v=self.value_j(j,t,e)
            return Box(v.l-G/16,v.r+eta),'contracted'
        # An all-fast bank uses BE. No uniform summation required.
        h=4
        while self.ev(h-2,0,p).r>G/16:h*=2
        self.capacity(h*len(self.a)+1)
        val=Mesh(self.B,min(self.D,F(1,8)),grid(self.a,h),e,True).solve(self.lp)
        return widen(val,G/16),'fast-only'
