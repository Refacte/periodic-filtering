"""Minimum history to within one period. Inputs (gain,z), A and excess
as rational strings. Rapid scalar certificates and rational convex fallback.
All bounds must be checked independently of the floating-point LP."""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
from history75 import bank,parse,check,bits,Box,box,T,expneg,bracket,taper
import critical73 as c73

def root(x,p):
    check(x>=0)
    u=1<<p
    y=isqrt(int(x*u*u))
    return Box(F(y,u),F(y+1,u))

def swift(x,p):
    h=F(1,1<<p)
    return Box(max(0,c73.decay(x.r,p)-h),min(1,c73.decay(x.l,p)+h))

def wide(B):return B.r-B.l

def candidate_distances(H,D):
    D=F(D)
    b,s=taper(H//3,D)
    return [u for u in range(max(1,s-2),min(H,s+2)+1)
            if u%3!=2 and F(u,2)+D/u==b]

class Inverse:
    def __init__(self,poles,A,eps,lp=True):
        self.poles=tuple((parse(c),parse(z)) for c,z in poles)
        self.B=bank(self.poles)
        self.A=parse(A); self.D=2*self.A; self.eps=parse(eps)
        check(self.eps>0 and self.A>=0)
        self.mu=sum(c/l for c,l in self.B)
        self.T0=sum(c/l**2 for c,l in self.B)
        self.C=1/min(l for c,l in self.B)+self.D+F(1,2)
        self.chi=self.eps/(4*(1+self.C))
        self.eta=min(F(1,4),self.chi/128)
        self.cap=F(1,20)
        self.L=5
        # Avoid materializing 2**(enormous input rate).
        W=bits(1024/self.eta)+10
        while sum(c*(l-self.cap)/(self.cap*l*l)*F(1,1<<min(W,int(l*self.L)))
                  for c,l in self.B if l>self.cap)>self.eta:
            self.L+=3
        self.cut=self.L+7+6
        self.lp=lp
        self.trace=[]
        self.full=None

    def whole(self):
        if self.full is not None:return self.full
        if all(3*l<=2 for c,l in self.B):
            p=bits(512*(1+self.T0+self.mu+1/min(l for c,l in self.B))**2/self.eta)+16
            rt=root(F(3),p)
            v=Box(0)
            for c,l in self.B:
                frac=(expneg(F(13,4)*l,p)-expneg(F(19,4)*l,p))/(1-expneg(3*l,p))
                v+=c*((1-(2-rt)*(2-rt)/2)/l+(1-2*(1-expneg(rt*l,p)+frac))/l**2)
            self.full=v
        else:
            e=self.eta/8
            while True:
                sol=c73.solve(self.poles,self.A,e,use_lp=self.lp)
                self.full=Box(*c73.value_bounds(sol))-self.A
                if wide(self.full)<=self.eta:break
                e/=4
        check(wide(self.full)<=self.eta)
        return self.full

    def envelope(self,H,PH):
        """Value of a scalar concave relaxation with error at most 1/2.
        Each proposed v certifies a lower bound and a tangent upper bound."""
        mu=self.mu; vmax=taper(H//3,self.D)[0]
        p=96+bits((1+H+vmax+mu+self.T0)**6)
        rt=root(F(2),p)
        def value(x,j):
            x=box(x)
            x=Box(max(0,x.l),max(0,x.r))
            return sum((c/l**j*swift(x*l,p) for c,l in self.B),Box(0))
        def evalpoint(v):
            if 2*v>=H:
                return box(self.T0+(v-H)*mu+H*H*F(1,2)-v*H),box(mu-H)
            if (H-v)**2>=2*v*v:
                x=H-(1+rt)*v
                y=H-(1+rt/2)*v
                return (2*value(y,2)-value(x,2),
                        (2+rt)*value(y,1)-(1+rt)*value(x,1))
            y=root(H*H*F(1,2)-H*v,p)
            if y.l<=0:return None,None
            return ((v-H+2*y)*mu-self.T0+2*value(y,2),
                    mu-H*(mu-value(y,1))/y)
        lo,hi=F(0),vmax
        for i in range(3+bits(64*(H+mu+1)*(vmax+1))):
            v=hi if i==0 else (lo+hi)/2
            j,d=evalpoint(v)
            if j is None:break
            top=j.r+max(F(0),d.r*(hi-v),d.l*(lo-v))
            if top+F(1,2)<self.eps:return True
            if j.l-F(1,2)+F(3,5)*PH.l>self.eps:return False
            if top-j.l<F(1,64):break
            if d.l>0:lo=v
            elif d.r<0:hi=v
            else:break
        return None

    def locate(self,H):
        # Caller has certified P(H)>chi for a long record.
        # None denotes a short-record or localized-prefix case.
        d0=H-self.cut
        if d0<=100:return None
        D=self.D; L=self.L
        p=bits(8192*(1+self.mu+self.T0)**3*(1+H)**3*(1+D)/self.eta**2)+64
        a=1/root(F(2),p)
        def primitive(x,n):
            x=box(x)
            check(x.l>=L)
            v=Box(0)
            for c,l in self.B:
                r=min(l,self.cap)
                v+=c/l/r**n*swift(l*L+r*(x-L),p)
            return v
        def test(d):
            q=primitive(H-d,0)
            check(q.l>0)
            return primitive(H-a*d,0)/q-a
        cap=root(2*D,p)*(1+root(F(2),p))
        if cap.r>d0:
            w=test(F(d0))
            if w.r>=0:
                check(w.l>=-F(1,H))
                return None
        left,right=F(0),F(d0)
        tol=self.eta/(64*(1+self.mu))
        def clip(l,r):return Box(min(l,cap.l),min(r,cap.r))
        while wide(clip(left,right))>tol:
            x=(2*left+right)/3
            y=(left+2*right)/3
            u=test(x)
            if u.l>0:left=x
            elif u.r<0:right=x
            else:
                check(test(y).r<0)
                right=y
        d=clip(left,right)
        t=H-d; r=H-a*d
        J=2*primitive(r,1)-primitive(t,1)
        b=primitive(r,0)
        check(wide(J)<=self.eta and wide(b)<=self.eta)
        self.fast_end = d.l >= 25
        return J,b

    def finite(self,H):
        """Internal. Requires AV localization if H > self.cut + 100."""
        D=self.D
        if H<=self.mu and 2*D>=H*(H-2):
            return Box(self.T0-H*self.mu/2+D*(self.mu/H-1)), 'two-tap'
        last=min(H,self.cut+100)
        xs=sorted({0,H}|{x for x in range(1,last+1) if x%3!=1}|
                  {H-s for s in candidate_distances(H,D)})
        f=Finite(self,xs)
        v=c73.run(f,self.lp)
        return v,'prefix' if last<H else 'finite'

    def decide(self,k):
        # +1 for strict success at k, -1 for strict failure at k-1.
        H=3*k
        check(self.D>1 and k>1)
        p=bits(128*(1+self.T0+self.mu)/self.eta)+16
        PH=sum((c/l*expneg(H*l,p) for c,l in self.B),Box(0))
        if PH.l<=self.chi:
            check(PH.r*self.C<self.eps)
            route,ok='tail',True
        else:
            e=self.envelope(H,PH)
            if e is not None:
                self.trace.append((k,"envelope",e))
                return 1 if e else -1
            loc=self.locate(H)
            if loc is not None:
                J,b=loc
                upper=J.r+F(2,5)*b.r+2*self.eta
                lower=J.l+F(24,25)*b.l-2*self.eta
                route='scalar'
            else:
                val,route=self.finite(H)
                full=self.whole()
                check(wide(val)<=2*self.eta)
                upper=val.r-full.l
                lower=val.l-full.r-2*self.eta+F(3,5)*PH.l
            check(lower>upper)
            ok=upper<self.eps
        self.trace.append((k,route,ok))
        return 1 if ok else -1

    def sharpen(self,pair):
        """Optional single additional horizon probe. Supply the pair from run()."""
        l,r=pair
        if l==r or self.D<=1:return pair
        check(0<l and r==l+1)
        H=3*l
        # With zero separation payment, the envelope tests this horizon only.
        e=self.envelope(H,Box(0))
        if e is not None:return (l,l) if e else (r,r)
        p=bits(128*(1+self.T0+self.mu)/self.eta)+16
        PH=sum((c/u*expneg(H*u,p) for c,u in self.B),Box(0))
        if PH.l<=self.chi:
            check(PH.r*self.C<self.eps)
            return l,l
        s=self.locate(H)
        if s is None:return pair
        J,b=s
        up=F(1,10) if self.fast_end else F(2,5)
        self.same=(J.l-b.r/10-2*self.eta,J.r+up*b.r+2*self.eta)
        if self.same[0]>self.eps:return r,r
        if self.same[1]<self.eps:return l,l
        return pair

    def run(self):
        l,r=bracket(self.poles,self.A,self.eps)
        self.initial=(l,r)
        while r-l>1:
            k=(r+l)//2
            if self.decide(k)>0:r=k
            else:l=k
        return l,r

def invert(poles,A,eps,lp=True):
    obj=Inverse(poles,A,eps,lp)
    return obj.sharpen(obj.run())


class Finite:
    """Scale heights to [0,2]. Any sign function gives a global minorant.
    The oracle only needs a close sign at the point queried."""
    def __init__(self,task,xs):
        self.x=list(map(F,xs)); H=self.x[-1]
        A,D,mu=task.A,task.D,task.mu
        U=self.U=4*(2*task.T0+A*(1+2*mu/H)+H*mu/2)+mu+1
        self.d=d=len(xs)-2
        check(d>=2)
        self.eta=task.eta/2
        self.D=U*(1+H+3*D)  # Lipschitz majorant in the unit box
        self.p=p=bits(16384*(d+2)*(1+U+H)**3/self.eta)+4
        self.h=h=F(1,1<<p)
        self.err=self.eta/16
        self.B=task.B
        self.prec=p+bits(1+mu+task.T0)+6
        self.ev=lru_cache(maxsize=8192)(self._ev)
        self.zero=(F(0),)*(d+1)
        self.const=lambda x:(x,)+self.zero[1:]
        self.nodes=B=[self.const(mu)]+[(-U,)+tuple(U*(i==j) for i in range(d))
                   for j in range(d)]+[self.zero]
        slopes=[self.const(F(-1))]
        for i in range(d+1):
            a=1/(self.x[i+1]-self.x[i])
            slopes.append(c73.combine([(a,B[i+1]),(-a,B[i])]))
        slopes.append(self.zero)
        self.noise=[[self.zero,c73.combine([(D,u),(-D,v)])] for u,v in zip(slopes,slopes[1:])]
        self.tail=self.ev(H)[2]

    def _ev(self,x):
        # Signed error at most h for each of P, P', T.
        v=[F(),F(),F()]
        for c,l in self.B:
            z=c*c73.decay(l*x,self.prec)
            v[0]+=z/l; v[1]-=z; v[2]+=z/(l*l)
        return tuple(round(u/self.h)*self.h for u in v)

    def slab(self,i,v):
        x,y=self.x[i:i+2]
        w=y-x
        L,R=self.nodes[i:i+2]
        b=c73.at(L,v)
        m=(c73.at(R,v)-b)/w
        def k(t):return self.ev(t)[0]-b-(t-x)*m
        h=self.h
        a,z=x,y
        while z-a>h:
            r=(a+z)/2
            if self.ev(r)[1]<m:a=r
            else:z=r
        mid=(a+z)/2
        def edge(u):
            t=mid
            while abs(t-u)>h:
                r=(t+u)/2
                if k(r)<0:t=r
                else:u=r
            return t
        l=r=mid
        if k(mid)<-2*h:
            l,r=edge(x),edge(y)
        right=w/2-(r-l)*(l+r-2*x)/w
        left=w-2*(r-l)-right
        val=self.ev(x)[2]-self.ev(y)[2]-2*(self.ev(l)[2]-self.ev(r)[2])
        if i==0:val+=self.tail
        return c73.combine([(1,self.const(val-8*h)),(-left,L),(-right,R)])

    def oracle(self,v):
        check(len(v)==self.d and all(0<=t<=2 and type(t) in (F,int) for t in v))
        G=[self.slab(i,v) for i in range(self.d+1)]
        row=c73.combine([(1,a) for a in G+[max(g,key=lambda a:c73.at(a,v)) for g in self.noise]])
        return G,row,c73.at(row,v)+self.err

    def output(self,v,bound,mode,calls):
        upper=self.oracle(v)[2]
        return Box(upper-bound-self.err,upper)

