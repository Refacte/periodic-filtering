'''Independent checks of the gain windows. Run python -B -S signcheck88.py.
Reuse only POS and NEG as data. Floating approximations propose probes.
Every accepted sign and margin uses integer or Fraction comparisons.
'''
from fractions import Fraction as F
from functools import lru_cache
from math import exp
from intervals87 import NEG as neg_data, POS as pos_data
NEG,POS = list(neg_data),list(pos_data)

def demand(condition, *args):
    if not condition:
        raise ArithmeticError(*args)

@lru_cache(None)
def decay(x):
    # Reciprocal positive series. Bound the omitted terms by a geometric series.
    if x < 0:
        a,b = decay(-x)
        return 1/b,1/a
    demand(x<=81)
    n,d = x.numerator,x.denominator
    Q=1<<144
    lo=hi=u=v=Q
    N=90 if x<=11 else 280
    for i in range(1,N+1):
        u = (u*n)//(d*i)
        v = -((-v*n)//(d*i))
        lo+=u
        hi+=v
    demand(2*n<d*(N+1))
    return F(Q,hi+v),F(Q,lo)

def weights(C,j,rad):
    # Compute at the full argument directly, including negative offsets.
    R=[decay((9+e)*j) for e in [-2*rad,2*rad]]
    return C[0]/(C[0]+max(a[1] for a in R)), C[1]/(C[1]+min(a[0] for a in R))

def candidates(x,y,W,rad):
    x,y,h=map(float,(x,y,rad))
    for w in map(float,W):
        for a in (10-h,10+h):
            for s in (1-h,1+h):
                c=(1-y)*((1-w)*exp(-a)+w*exp(-s))
                def v(t):
                    return (1-w)*exp(-a*t)+w*exp(-s*t)-(1-t)*(1-x)-t*c
                def dv(t):
                    return 1-x-c-(1-w)*a*exp(-a*t)-w*s*exp(-s*t)
                def solve(u,b,f):
                    for _ in range(60):
                        m=(u+b)/2
                        if f(m)<0:u=m
                        else:b=m
                    return (u+b)/2
                m=solve(0.,1.,dv)
                yield (0 if x<=0 else solve(m,0.,v),1 if y<=0 else solve(m,1.,v))

def enclosure(x,y,W,t,rad):
    # Linear interpolant in each rate at this fixed t. The modal second
    # derivative lies in [-L,L], hence the error is at most L*rad^2/2.
    def component(c):
        b0,b1=c-rad,c+rad
        pair=[(decay(b*t),decay(b)) for b in (b0,b1)]
        L=t*max(abs(t*pair[0][0][1]-(1-y)*pair[1][1][0]),abs(t*pair[1][0][0]-(1-y)*pair[0][1][1]))
        err=L*rad**2/2
        lo=min(A[0]-t*(1-y)*B[1] for A,B in pair)-err
        hi=max(A[1]-t*(1-y)*B[0] for A,B in pair)+err
        dlo=-b1*pair[0][0][1]-(1-y)*pair[0][1][1]
        dhi=-b0*pair[1][0][0]-(1-y)*pair[1][1][0]
        return lo,hi,dlo,dhi
    A,S=component(10),component(1)
    def mix(i,which):
        return which((1-w)*A[i]+w*S[i] for w in W)
    return (mix(0,min)-(1-t)*(1-x),mix(1,max)-(1-t)*(1-x),
            mix(2,min)+1-x,mix(3,max)+1-x)

@lru_cache(None)
def witness(x,y,W,rad,inner):
    demand(x<1 and y<1 and 0<=W[0]<=W[1]<=1)
    roots=list(candidates(x,y,W,rad))
    scale=1<<40
    def probe(side):
        if (x,y)[side]<=0:
            return F(side)
        direction=1 if inner==(side==0) else -1
        est=(max if direction>0 else min)(row[side] for row in roots)
        for n in range(4,27):
            t=F(round(scale*est)+direction*(1<<n),scale)
            if not 0<t<1: continue
            lo,hi,dl,dh=enclosure(x,y,W,t,rad)
            if (inner and hi<0) or (not inner and lo>0 and (dh<0 if side==0 else dl>0)):
                return t
        raise ArithmeticError('no signed probe',side,float(x),float(y),inner,W)
    u,v=probe(0),probe(1)
    demand(0<=u<v<=1)
    return (1-u)**2-(1-v)**2,v*v-u*u

def verify(rad,eta,slope):
    demand(0<rad<F(1,2) and 0<eta<1 and slope>0)
    low=(F(0),F('.1'))
    high=F('.999286'),F('.99948')
    slow=(F(0),F('.22'))
    head=(F(0),F(1,10**12))
    tail=(1-F(1,10**18),F(1))
    margins=[]
    def inspect(x,y,z,A,B):
        for i in range(2):
            k=witness(x[1-i],y[i],A,rad,i==0)[1]
            h=witness(y[i],z[1-i],B,rad,i==0)[0]
            margins.append((1-2*i)*(k+h-1))
    for x,y in ((low,high),(high,low)):
        inspect(x,y,x,head,head)
    inspect(slow,slow,slow,tail,tail)
    for table,m,center in ((NEG,-7,F(1,2)),(POS,-3,F(1000))):
        C=(center*(1-eta),center*(1+eta))
        I={j:(F(x,10**14),F(y,10**14)) for j,(x,y) in enumerate(table,m)}
        demand(len(I)==6-m and all(x<y<1 and (y<0 if j==1 and m==-7 else x>0) for j,(x,y) in I.items()))
        demand(I[m][1]<low[1] and I[5][1]<slow[1])
        I[m-1],I[6]=high,slow
        W={j:weights(C,j,rad) for j in range(m-1,6)}
        demand(W[m-1][1]<head[1] and W[5][0]>tail[0])
        for j in range(m,6):
            inspect(I[j-1],I[j],I[j+1],W[j-1],W[j])
        if m==-7:
            # Independent modal bound. Enclose each mode separately.
            def cost(b):
                return (1-I[0][0])-2*(1-I[1][1])*decay(b+rad)[0]+(1-I[2][0])*decay(2*(b-rad))[1]
            excess=max((cost(10)+c*cost(1))/(1+c) for c in C)
            demand(excess < -slope, 'tap',float(excess))
    demand(len(margins)==50 and min(margins)>0,'margin',float(min(margins)))
    return min(margins),-excess

def scalar_checks():
    # The kernel-only proof's coarse constants, using 2.7 < e < 3.
    lo=F(27,10)
    eps=F(1,10**6)
    demand(6/lo**16 < eps and 16/lo**14 < F(1,1000))
    demand(1-1/lo**2 > F(71,100) and F(71,100)**2 > F(1,2))
    t=F(1,10**5)
    demand((1-t)*F(1,1000)>19*t and 1-(1-t)**2>2*eps)
    y=F(15,10000)
    demand(y*y>2*eps and 3*y/(1-y)< F(5,1000))
    demand(F(1,24)*(F(1,8)-F(1,2000))>F(5,1000))
    demand((1-F(1,8))**2-(1-F(1,4))**2>2*y)
    tau=4*eps
    demand(3*eps/(1-eps)<tau and 2*tau/(1-tau)<10*eps)
    demand(F(1,8)/tau-2>4 and 2*tau*6+tau*(2+6*tau)<4)
    demand(16*6**7<2200**2 and lo**4>48 and lo**2>6)
    demand(F(128*32+4+2*5,31)<134 and F(2,3)*lo**2>1)
    demand(F(68,32)+64+F(12,32)<67 and 6*2200**2*2<6*10**7 and lo**4>32)

if __name__=='__main__':
    scalar_checks()
    print('PASS kernel-only scalar comparisons')
    rad,eta,target=F(1,10**5),F(1,100),F(5199,100000)
    gap,loss=verify(rad,eta,target)
    demand(gap>F(93631,10**11))
    print('PASS 50 faces independently, margin > 9.3631e-7 and loss > .05199')
    gap,loss=verify(F(501,50000000),F(5001,500000),target)
    demand(gap>F(3,10**7))
    print('PASS rate radius .00001002 and relative gain-coordinate radius .010002')
    for bad in [(rad*2,eta,target),(rad,eta*2,target),(rad,eta,F(52,1000))]:
        try:
            verify(*bad)
        except ArithmeticError:
            continue
        raise ArithmeticError('unintended acceptance')
    print('PASS three overstated parameter or tap claims rejected by these boxes')
    rejected=0
    for tab in (POS,NEG):
        for frac in [10,2]:
            for j,(u,v) in enumerate(tab):
                for side in range(2):
                    # Shrink, preserving all center sign and ordering checks.
                    tab[j]=(u+(v-u)//frac,v) if side==0 else (u,v-(v-u)//frac)
                    try:
                        verify(rad,eta,target)
                    except ArithmeticError:
                        rejected+=1
                    finally:
                        tab[j]=(u,v)
    demand(rejected==88)
    print('PASS 88 single-sided box contractions rejected')
