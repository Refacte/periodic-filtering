"""Independent rational posterior certificate in period units, sections BW onward, allowing consecutive bridges.
The certifier needs only the standard library and previous local modules.
The optional mpmath proposal solver has no role in acceptance.
"""
from fractions import Fraction as F
from dataclasses import dataclass
from functools import lru_cache
from inverse76 import swift,box,Box,bits,wide,check,parse
from bulk78 import roots,out

@dataclass
class Result:
    value: Box                 # shifted full radius
    nominal: Box               # unscaled integer-grid trial integral
    linear: F                  # discontinuous secant bound
    quadratic: F               # continuous prefix correction plus noise
    tail: F                    # joint tail bound
    scale: F
    shift: F
    velocities: tuple
    alternating: bool
    centered_value: Box | None
    blocks: tuple

def norm(x):return max(abs(x.l),abs(x.r))

def read_bank(bank):
    B=tuple((parse(c),parse(l)) for c,l in bank)
    check(B and all(c>0 and l>0 for c,l in B) and sum(c for c,l in B)==1)
    return B

def cert(bank,D,velocities,phases=(0,),precision=100,alternating=False,blocks=()):
    B=read_bank(bank)
    D=parse(D)
    a=tuple(sorted(map(parse,phases)))
    V=tuple(map(parse,velocities))
    n=len(V)-1
    check(a and a[0]==0 and a[-1]<1 and len(set(a))==len(a))
    check(D>=0 and n>=1 and abs(V[n])<=F(1,2))
    if not alternating:check(-F(1,4)<=V[n]<=0)
    blocks=tuple((parse(count),parse(v)) for count,v in blocks)
    check(not (blocks and alternating))
    check(all(t>=0 and t.denominator==1 and -F(1,4)<=v<=0 for t,v in blocks))
    check(isinstance(precision,int) and precision>=8)
    k=precision+30+bits((n+2)*(1+1/min(l for c,l in B)**2))
    @lru_cache(None)
    def exp(x):return swift(box(x),k)
    def jets(t):
        w=[(c*exp(l*t),l) for c,l in B]
        return tuple(sum((c*l**j for c,l in w),Box(0)) for j in (-2,-1,0,1))
    cells=[]
    lo=hi=F()
    # All integer endpoint heights vanish. Check the exact two moments.
    for i in range(n+1):
        u,v=V[i],V[min(i+1,n)]
        if i==n and alternating:
            amp=max(abs(u)*t*(1-t) for t in a)
            lo,hi=min(lo,-amp),max(hi,amp)
            break
        check(1+u>v)
        p,q=roots(u,v)
        check(0<=p<q<=1)
        check(u+1-2*(q-p)==v and u+F(1,2)-(1-p)**2+(1-q)**2==0)
        if i==0:check(p==0)
        for t in a:
            val=u*t+t*t/2-max(0,t-p)**2+max(0,t-q)**2
            lo,hi=min(lo,val),max(hi,val)
        cells.append((p,q))
    # Blocks specify (number of stationary cells, next velocity).
    # A zero length gives consecutive bridges. Checking unused stationary
    # profiles as well can only enlarge the allowed sample range.
    # One bridge consumes an extra cell after every finite block.
    u=V[n]
    jumps=[]
    for count,v in blocks:
        p,q=roots(u,v)
        check(0<=p<q<=1)
        check(u+1-2*(q-p)==v and u+F(1,2)-(1-p)**2+(1-q)**2==0)
        for speed,first,second in [(u,p,q),(v,F(1,4)-v,F(3,4)-v)]:
            for t in a:
                val=speed*t+t*t/2-max(0,t-first)**2+max(0,t-second)**2
                lo,hi=min(lo,val),max(hi,val)
        jumps.append((count,u,p,q,v))
        u=v
    scale=min(F(1),D/(hi-lo)) if hi>lo else F(1)
    shift=hi*scale
    T,P,N,f=jets(F())
    nominal=T+P*V[0]
    # Continuous adjusted polygon joins successive LEFT secant heights.
    sec=[]
    for i,(p,q) in enumerate(cells[:n]):
        A,U,_,_=jets(i+p)
        C,W,_,_=jets(i+q)
        slope=(W-U)/(q-p)
        left=U-slope*p
        right=U+slope*(1-p)
        T,P,N,f=jets(F(i+1))
        sec.append((left,right,slope,(q-p)*f.l/4))
        nominal+=2*(C-A)
    v=V[n]
    nominal-=T+P*v
    H=Box(0)
    exterior=Box(0)
    tail=F()
    center=None
    centered=(len(B)==1 and B[0][1]<=F(1,2**25) and n>=2 and len(a)==1)
    if centered:prefix=nominal
    for c,l in B:
        mass=c*exp(n*l)
        t=exp(l/2)
        p=1/(2*(1+t))
        u=F(1,4)-p
        factor=2*swift(l*p,k)/(1+t)
        H+=mass*factor/l
        exterior-=mass*factor*(1-exp(l))/l
        if centered:
            weighted=mass*((1-factor*(1-l*u))/l**2+(1-factor)*v/l)
            left_slope=-mass*factor*(1-exp(l))/(l*exp(l))
            central_slope=(left_slope+exterior)/2
        if jumps:
            def mean(speed):
                bv=2*exp(l*(F(1,4)-speed))/(1+t)
                return speed/l+(1-bv)/l**2
            pos=F(n)
            val=Box(0)
            for count,before,p0,q0,after in jumps:
                end=pos+count
                val+=c*(exp(l*pos)-exp(l*end))*mean(before)
                piece=(before-after*exp(l))/l+(1-exp(l)-2*exp(l*p0)+2*exp(l*q0))/l**2
                val+=c*exp(l*end)*piece
                pos=end+1
            val+=c*exp(l*pos)*mean(after)
            nominal+=val
            dual=mass*((1-factor*(1-l*u))/l**2+(1-factor)*v/l)
            tail+=max(F(),(dual-val).r)
        elif alternating:
            alt=mass*v*(1/l-2*(1-exp(l))/(1+exp(l))/l**2)
            nominal+=alt
            dual=mass*((1-factor*(1-l*u))/l**2+(1-factor)*v/l)
            tail+=max(F(),(dual-alt).r)
        else:
            common=2*exp(l*(F(1,4)-v))/(1+t)
            nominal+=mass*(v/l+(1-common)/l**2)
            tail+=mass.r*norm(v-u)**2/2
    cost=lin=noise=F()
    prev=Box(-1)
    for i,(left,right,slope,s) in enumerate(sec):
        nxt=sec[i+1][0] if i+1<n else H
        err=norm(nxt-right)
        lin+=err*(F(5,8)+abs(V[i+1]))
        cost+=min(err,4*err**2/s) if s>0 else err
        curr=nxt-left
        noise+=max(F(),(prev-curr).r)
        prev=curr
    if centered:
        charge=noise+max(F(),(prev-central_slope).r)
        val0=prefix+weighted
        center=out(Box(val0.l,val0.r+cost+min(D,F(1,8))*charge),precision+8)
    noise+=max(F(),(prev-exterior).r)
    quad=cost+min(D,F(1,8))*noise
    lower=max(F(),scale*nominal.l-shift)
    upper=min(F(1,8),nominal.r+min(lin,quad)+tail)
    val=out(Box(lower,upper),precision+8)
    return Result(val,out(nominal,precision+10),lin,quad,tail,scale,shift,V,alternating,center,blocks)

def propose(bank,n,precision=100,first_count=None,terminal=None):
    """Untrusted tridiagonal Newton proposal for n prefix cells, n>=2.
    The first switch at zero is imposed exactly after rounding.
    """
    import mpmath as mp
    B=read_bank(bank)
    check(n>=2)
    bits0=precision+bits(1+1/min(l for c,l in B)**2)+50
    def num(a):return mp.mpf(a.numerator)/a.denominator
    with mp.workprec(bits0):
        w=[(num(c),num(l)) for c,l in B]
        U=lambda l:-mp.tanh(l/4)/4
        def average(i,j):
            mass=[(c*l**j*mp.exp(-i*l),l) for c,l in w]
            if j==0 and first_count is not None:
                mass=[(-c*mp.expm1(-int(first_count)*l),l) for c,l in mass]
            return sum(c*U(l) for c,l in mass)/sum(c for c,l in mass)
        y=[mp.mpf(0)]+[average(i,1) for i in range(1,n)]+[average(n,0)]
        if terminal is not None:y[-1]=num(F(terminal))
        def start(t):
            b=mp.sqrt(mp.mpf('.5')-t)
            return 2*b-b*b-mp.mpf('.5')
        data=[[(c*mp.exp(-l*i)/l,l) for c,l in w] for i in range(n)]
        def cell(i,u,v):
            h=1+u-v
            m=(mp.mpf('.5')-v)/h
            p,q=m-h/4,m+h/4
            A=C=da=dc=mp.mpf(0)
            for mass,l in data[i]:
                a=mass*mp.exp(-l*p)
                c=mass*mp.exp(-l*q)
                A+=a;C+=c;da-=l*a;dc-=l*c
            slope=(C-A)/(q-p)
            def at(t):
                L=(q-t)*(da-slope)/(q-p)
                R=(t-p)*(dc-slope)/(q-p)
                return (A+slope*(t-p),L*(-m/h-mp.mpf('.25'))+R*(-m/h+mp.mpf('.25')),
                        L*((m-1)/h+mp.mpf('.25'))+R*((m-1)/h-mp.mpf('.25')))
            return at(0),at(1)
        for _ in range(18):
            y[0]=start(y[1])
            C=[cell(i,y[i],y[i+1]) for i in range(n)]
            d=[mp.mpf(0)];r=[mp.mpf(0)]
            for i in range(1,n):
                a,b,c=C[i-1][1]
                z,g,h=C[i][0]
                if i==1:c+=b*(1-1/mp.sqrt(mp.mpf('.5')-y[1]))
                det=c-g-b*d[-1]
                d.append(-h/det)
                r.append((z-a-b*r[-1])/det)
            step=mp.mpf(0)
            change=mp.mpf(0)
            for i in range(n-1,0,-1):
                step=r[i]-d[i]*step
                change=max(change,abs(step))
                y[i]+=step
            if change<mp.mpf(2)**(-precision-6):break
        scale=1<<(precision+10)
        def rat(z):return F(int(mp.nint(z*scale)),scale)
        b=rat(mp.sqrt(mp.mpf('.5')-y[1]))
        return (2*b-b*b-F(1,2),F(1,2)-b*b)+tuple(rat(z) for z in y[2:])

def solve(bank,D,tolerance,phases=(0,),lengths=(4,6,8,12,16,32,64,128),precision=None):
    """Return the first accepted certificate, or the narrowest tried.
    The caller must check width. Unusable proposals may be skipped.
    """
    B=read_bank(bank)
    e=parse(tolerance)
    check(e>0)
    if precision is None:precision=max(72,bits(1/e)+20)
    best=cert(B,D,[F(1,2),-F(1,2)],phases,precision,True)
    for n in lengths:
        if wide(best.value)<=e:break
        try:V=propose(B,n,precision)
        except (TypeError,ArithmeticError,ValueError):continue
        m=0
        for u,v in zip(V,V[1:]):
            if abs(v)>F(1,2) or 1+u<=v:break
            p,q=roots(u,v)
            if not 0<=p<q<=1 or (m==0 and p!=0):break
            m+=1
        if not m:continue
        c=cert(B,D,V[:m+1],phases,precision,not -F(1,4)<=V[m]<=0)
        if wide(c.value)<wide(best.value):best=c
        if wide(best.value)<=e:break
    check(best is not None)
    return best

def drop(prev,cur,*,fast_step=0,fast_rest=0,fast_taper=0,shift_charge=0):
    """Use supplied rigorous enclosures of two centered problems at j-1,j
    (or right prices at j-2,j). Caller supplies upper bounds for fast
    mass lost between cuts, remaining fast mass, U_f and s*N_s.
    """
    step,rest,uf,sc=map(parse,(fast_step,fast_rest,fast_taper,shift_charge))
    check(min(step,rest,uf,sc)>=0)
    delta=prev.r-cur.l+step/8
    check(delta>=0)
    return Box(cur.l-4*delta-sc-uf-rest/4,cur.r+rest/8)

def segmented(bank,D,n,counts,phases=(0,),precision=100):
    """Optional proposal for a list of positive integer stationary lengths.
    Last infinite block follows the last unit bridge. Acceptance by cert.
    """
    import mpmath as mp
    B=read_bank(bank)
    counts=tuple(counts)
    check(counts and all(isinstance(i,int) and i>0 for i in counts))
    V=propose(B,n,precision,counts[0])
    with mp.workprec(precision+80):
        def num(a):return mp.mpf(a.numerator)/a.denominator
        def average(start,count):
            rates=[(num(c)*mp.exp(-num(l)*start),num(l)) for c,l in B]
            if count is not None:
                rates=[(-c*mp.expm1(-l*count),l) for c,l in rates]
            z=sum(-c*mp.tanh(l/4)/4 for c,l in rates)/sum(c for c,l in rates)
            scale=1<<(precision+10)
            return F(int(mp.nint(z*scale)),scale)
        blocks=[]
        pos=n
        for size,next_size in zip(counts,counts[1:]+(None,)):
            pos+=size+1
            blocks.append((size,average(pos,next_size)))
        return cert(B,D,V,phases,precision,blocks=blocks)
