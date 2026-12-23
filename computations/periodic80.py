"""Optional faster periodic decisions, same conventions as periodic78.
A posteriori full-radius checks. Keep periodic78 as the certified fallback.
"""
from fractions import Fraction as F
from math import ceil
from periodic78 import (Periodic as Previous,check,wide,bits,Box,distances,
                        Mesh,grid)
from posterior80 import solve as posterior,segmented

class Periodic(Previous):
    def __init__(self,*args,posterior_lengths=(4,6,8,12,16,32,64),**kw):
        super().__init__(*args,**kw)
        self.lengths=tuple(posterior_lengths)
        self.record=None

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
        elif self.m<1:gamma=max(min(F(1,8),(1-self.m)/4),self.ev(H-1,1,p).l/(32*self.mu))
        else:gamma=max(P.l,self.ev(H-1,1,p).l)/(32*self.mu)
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
        first=a[1] if len(a)>1 else F(1)
        if H<=self.mu and 2*self.D>=H*(H-first):
            u=Box(self.T0-H*self.mu/2+self.D*(self.mu/H-1))
        else:
            self.capacity((min(H,b+102)+1)*len(a)+3)
            xs=sorted(set(grid(a,min(H,b+102)))|{F(H)}|
                      {H-s for s in distances(a,H,self.D)})
            u=Mesh(self.B,self.D,xs,e).solve(self.lp)
        route='prefix' if H>b+102 else 'finite'
        def decision(v):
            if u.r-v.l<self.eps:return True
            if u.l-v.r+G>self.eps:return False
            return None
        for val,name in [(Box(0,F(1,8)),'interpolation'),
                         (self.record.value if self.record else None,'reused')]:
            if val is not None and decision(val) is not None:
                return decision(val),route+'-'+name
        for m in ((),)+tuple((k,) for k in self.lengths):
            try:
                new=posterior(self.B,self.D,G/4,self.a,m)
            except ImportError:
                break
            if self.record is None or wide(new.value)<wide(self.record.value):
                self.record=new
            if decision(new.value) is not None:
                return decision(new.value),route+'-posterior'
        rates=sorted({l for _,l in self.B})
        if len(rates)==2 and rates[1]<=1 and self.lengths:
            count=ceil(F(bits(rates[1]/rates[0]))/rates[1])
            try:
                new=segmented(self.B,self.D,max(self.lengths),[count],self.a,
                              max(80,bits(4/G)+24))
            except (TypeError,ArithmeticError,ValueError,ImportError):
                new=None
            if new is not None and decision(new.value) is not None:
                return decision(new.value),route+'-segmented'
        if len(rates)>=2 and self.lengths:
            from bank80 import multiscale,certified_blocks
            try:
                fn=certified_blocks if rates[-1]<=1 else multiscale
                new=fn(self.B,self.D,max(self.lengths),2,self.a,max(80,bits(4/G)+24))
            except (TypeError,ArithmeticError,ValueError,ImportError):
                new=None
            if new is not None and decision(new.value) is not None:
                return decision(new.value),route+'-multiscale'
        if len(self.a)>1 and len(self.a)<=256:
            from dense80 import enclosure,baseline
            val,_,_=baseline(self.a,self.D,self.B)
            if decision(val) is not None:return decision(val),route+'-shapes' 
            try:
                val,_=enclosure(self.a,self.D,self.B,16)
            except (ValueError,ArithmeticError,ImportError):
                val=None
            if val is not None and decision(val) is not None:
                return decision(val),route+'-dense'
        v,tag=super().full_cost(b,G,p,e,d==1 and not small and delta<=F(1,16))
        upper=u.r-v.l
        lower=u.l-v.r+G
        check(upper<lower)
        return upper<self.eps,('prefix' if H>b+102 else 'finite')+'-'+tag


