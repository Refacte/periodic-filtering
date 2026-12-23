"""Monotone node-mean block proposals. Direct rational verification is
independent of the floating threshold search. The relative theorem concerns
the exact mathematical construction, not the rounding of these proposals.
"""
from fractions import Fraction as F
from bisect import bisect_right
from posterior80 import read_bank,propose,cert,check,bits

def plan(bank,n,K=2,precision=110,max_bits=None):
    import mpmath as mp
    B=read_bank(bank)
    check(isinstance(K,int) and K>=1 and isinstance(n,int) and n>=0)
    check(isinstance(precision,int) and precision>=16)
    if max_bits is None:max_bits=16+max(bits(1/l)+bits(1/c) for c,l in B)
    with mp.workprec(precision+80):
        def num(t):return mp.mpf(t.numerator)/t.denominator
        rates=[(num(c),num(l)) for c,l in B]
        speeds=[-mp.tanh(l/4)/4 for c,l in rates]
        distinct=sorted(set(speeds))
        grid=set(distinct)
        for a,b in zip(distinct,distinct[1:]):
            grid.add((a+b)/2)
            for i in range(1,K):
                t=(b-a)*i*i/(2*K*K)
                grid.update([a+t,b-t])
        grid=sorted(grid)
        cuts=[(a+b)/2 for a,b in zip(grid,grid[1:])]
        def idx(j):
            logs=[mp.log(c)+mp.log(-mp.expm1(-l))-l*(n+max(0,j-1))+
                  (mp.log1p(mp.exp(-l)) if j else 0) for c,l in rates]
            shift=max(logs)
            v=[mp.exp(t-shift) for t in logs]
            mean=sum(a*b for a,b in zip(v,speeds))/sum(v)
            return bisect_right(cuts,mean)
        scale=1<<(precision+8)
        def rat(j):
            return F(int(mp.nint(grid[j]*scale)),scale)
        start=0;g=idx(0);v=rat(g)
        blocks=[]
        while g<len(grid)-1:
            a=start;b=max(1,start+1)
            while idx(b)<=g:
                a=b;b*=2
                if b.bit_length()>max_bits:return v,tuple(blocks)
            while b>a+1:
                j=(a+b)//2
                if idx(j)<=g:a=j
                else:b=j
            nxt=idx(b)
            check(nxt>g)
            blocks.append((b-start-1,rat(nxt)))
            g=nxt;start=b
        return v,tuple(blocks)

def multiscale(bank,D,n,K=2,phases=(0,),precision=110):
    B=read_bank(bank)
    v,blocks=plan(B,n,K,precision)
    V=propose(B,n,precision,terminal=v)
    return cert(B,D,V,phases,precision,blocks=blocks)


def rational_plan(bank,n,K=2,precision=90):
    """Certified approximate quantization. Distinct rates, maximum rate <=1.
    n is an explicit prefix length. The working precision may grow with n.
    At most 2*K*(r-1) transitions for r distinct rates.
    """
    from functools import lru_cache
    from math import ceil
    from posterior80 import Box,box,swift,wide
    B=read_bank(bank)
    check(isinstance(n,int) and n>=0 and isinstance(K,int) and K>=1)
    rates=sorted({l for c,l in B})
    check(len(rates)>=2 and rates[-1]<=1)
    l0=rates[0]
    floor=max(a*b*l*t*(l-t)**2 for a,l in B for b,t in B)/(4096<<(4*n))
    p=max(precision,16,(bits((32*K)**2/floor)+1)//2)
    eps=F(1,1<<p)
    check((32*K*eps)**2<=floor)
    J=1+ceil((2*p+1)/l0)
    guard=p+32+bits(1/(l0*max(c for c,l in B if l==l0)))
    @lru_cache(maxsize=16384)
    def E(t):return swift(box(t),guard)
    ref={l:F(1,4)-1/(2*(1+E(l/2))) for l in rates}
    def mid(x):return (x.l+x.r)/2
    def dyad(x):
        scale=1<<(p+6)
        return max(-F(int(scale*rates[-1]/16),scale),min(F(0),F(round(x*scale),scale)))
    exact=[ref[l] for l in reversed(rates)]
    levels=[dyad(mid(exact[0]))]
    for a,b in zip(exact,exact[1:]):
        for j in range(1,2*K+1):
            r=F(min(j,2*K-j)**2,2*K*K)
            l=(1-r)*a+r*b if j<=K else r*a+(1-r)*b
            q=dyad(mid(l))
            check(max(abs(q-l.l),abs(q-l.r))<=eps)
            levels.append(q)
    check(max(abs(levels[0]-exact[0].l),abs(levels[0]-exact[0].r))<=eps)
    levels.sort()
    @lru_cache(None)
    def mean(j):
        u=w=Box(0)
        for c,l in B:
            weight=c*(1-E(l))*E((l-l0)*(n+max(j-1,0)))
            if j:weight*=1+E(l)
            u+=weight*ref[l];w+=weight
        val=u/w
        check(wide(val)<=eps/2)
        return val
    cuts=[]
    targets=[(a+b)/2 for a,b in zip(levels,levels[1:])]
    for t in targets:
        lo,hi=-1,J
        while hi>lo+1:
            j=(hi+lo)//2
            if mid(mean(j))>=t:hi=j
            else:lo=j
        cuts.append(hi)
    cuts.sort()
    for j,t in zip(cuts,targets):
        if j>0:check(mean(j-1).r<=t+eps)
        if j<J:check(mean(j).l>=t-eps)
    runs={0:levels[0]}
    for j,t in zip(cuts,levels[1:]):
        if j<J:runs[j]=t
    v=runs[0];start=0;blocks=[]
    for j,t in sorted(runs.items()):
        if (v if not blocks else blocks[-1][1])==t:continue
        blocks.append((j-start-1,t))
        start=j
    check(all(a>=0 for a,b in blocks) and len(blocks)<=2*K*(len(rates)-1))
    return v,tuple(blocks),p,J

def certified_blocks(bank,D,n,K=2,phases=(0,),precision=100):
    B=read_bank(bank)
    v,blocks,p,J=rational_plan(B,n,K,precision)
    V=propose(B,n,precision,terminal=v)
    return cert(B,D,V,phases,precision,blocks=blocks)

