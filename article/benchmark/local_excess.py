"""A posteriori excess for the mixed septic prefix, with exact finite witnesses.

Place alongside verify.py. No LP or special-function quadrature required.
"""
from pathlib import Path
import math,sys,json
from verify import A,arb,ctx,decimal
from cases import *
if not __debug__: raise RuntimeError('Assertions must be enabled')
ctx.prec=320

def poly(j,k):
    if j<4*k:return [F(1)]
    x=5*k-j
    # 1-F(v)=F(1-v) with the septic transition F.
    return [sum(F(b*math.comb(m,i)*x**(m-i)*(-1)**i,k**m)
                for b,m in [(35,4),(-84,5),(70,6),(-20,7)] if i<=m) for i in range(8)]

class Density:
    def __init__(self,j,k,rates):
        self.coeff=list(map(A,poly(j,k)))
        self.terms=[((-A(r*j)).exp()/len(rates),A(r)) for r in rates]
    def moments(self,t):
        t=A(t)
        out=[arb(0),arb(0),arb(0)]
        for w,l in self.terms:
            e=(-l*t).exp()
            J=[1-e];pt=arb(1)
            for m in range(1,len(self.coeff)+2):
                pt*=t
                J.append(m*J[-1]/l-pt*e)
            for i in range(3):
                out[i]+=w*sum(q*J[d+i] for d,q in enumerate(self.coeff))
        return out

def cuts(d,left,slope):
    # Untrusted approximations to switch positions.
    f=[0.0]*(len(d.coeff)+24)
    for i,q in enumerate(d.coeff):
        for w,l in d.terms:
            s=float(q*w*l)
            for z in range(24):
                f[i+z]+=s
                s*=-float(l)/(z+1)
    def poly(t,order):
        v=0.
        for j in range(len(f)-1,-1,-1):
            v=t*v+f[j]/(j+1)/(j+2 if order==2 else 1)
        return float(slope)+v*t if order==1 else float(left)+t*(float(slope)+v*t)
    def bisect(x,y,m):
        sign=poly(x,m)>0
        for _ in range(49):
            z=(x+y)/2
            if (poly(z,m)>0)==sign:x=z
            else:y=z
        return (x+y)/2
    t=[0.,1.]
    if poly(0,1)<0<poly(1,1): t.insert(1,bisect(0.,1.,1))
    candidates=t[:]
    for x,y in zip(t,t[1:]):
        if poly(x,2)*poly(y,2)<0:candidates.append(bisect(x,y,2))
    u=sorted(set(map(F,candidates)))
    assert u[0]==0 and u[-1]==1
    return u

def evaluate(d,left,right,z,v,a,b):
    W,U,T=d.moments(1)
    assert W>0 and T>0 and U>T and W>U
    def area(x):
        w,u,t=d.moments(x)
        x=A(x)
        return ((T-t)-2*x*(U-u)+x*x*(W-w))/2
    lower=W*A(z)+U*A(v)+T/2-2*(area(a)-area(b))
    slope=right-left-W+U
    val=left;der=slope;total=arb(0);high=arb(0);low=arb(0)
    x=F(0)
    for y in cuts(d,left,slope)[1:]:
        w,u,t=d.moments(y)
        r=A(y)
        newval=left+r*slope+r*w-u
        newder=slope+w
        newtotal=r*left+r*r*slope/2+(r*r*w-2*r*u+t)/2
        h=A(y-x)
        positive=val.max(newval).max(0)
        negative=(-val).max(-val-h*der).min((-newval).max(h*newder-newval)).max(0)
        low+=abs(newtotal-total)
        high+=abs(newtotal-total)+2*h*positive.min(negative)
        x,val,der,total=y,newval,newder,newtotal
    assert x==1 and (val-right).contains(0)
    return lower,slope,der,low,high

def prefix(row,k,rates,D):
    z=[max(-D,min(F(0),F(t))) for t in row['z']]
    v=list(map(F,row['v']))
    q=list(map(A,row['Q']))
    n=5*k
    assert len(q)==len(z)==len(v)==n+1 and q[0]==q[-1]==0
    scale=max([F(1)]+[(v[j+1]-v[j])**2+4*abs(z[j+1]-z[j]-(v[j]+v[j+1])/2) for j in range(n)])+F(1,10**16)
    z=[t/scale for t in z]
    v=[t/scale for t in v]
    assert all(-D<=t<=0 for t in z)
    witness=upper=low=noise=last=arb(0)
    for j in range(n):
        m=(1+v[j]-v[j+1])/2
        assert 0<m<1
        c=(z[j+1]-z[j]-v[j]-F(1,2)+2*m)/(2*m)
        a,b=c-m/2,c+m/2
        assert 0<=a<b<=1
        assert v[j]+1-2*(b-a)==v[j+1]
        assert z[j]+v[j]+F(1,2)-(1-a)**2+(1-b)**2==z[j+1]
        d=Density(j,k,rates)
        lo,sl,der,l,h=evaluate(d,q[j],q[j+1],z[j],v[j],a,b)
        noise+=A(D)*(sl-last).max(0)
        witness+=lo;low+=l;upper+=h;last=der
    noise+=A(D)*(-last).max(0)
    assert upper+noise>=witness>0 and upper-low<A(F(1,10**11))
    return [decimal(witness),decimal(low+noise),decimal(upper+noise,True),
            decimal((upper+noise-witness).max(0),True)]

def lines(witnesses,prices):
    yield 'case,rule,finite_witness_lo,prefix_cost_lo,prefix_cost_hi,absolute_excess_upper'
    for name in CASES:
        a,rates,D=settings(name)
        if len(a)!=1:continue
        rows=json.loads((witnesses/(name+'.json')).read_text())
        record=json.loads((prices/(name+'.json')).read_text())
        for B in budgets(a):
            row=rows[str(B)]
            # Check the actual published prefix. Changing the finite witness costs no validity.
            row['Q']=record['S'+str(B)]['Q']
            yield ','.join([name,'C'+str(B)]+prefix(row,B//8,rates,D))

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    if sys.argv[1:]==['--check']:
        assert list(lines(here/'prefix',here/'standard'))==(here/'prefix.csv').read_text().splitlines()
        print('PASS 15 finite-prefix excess bounds')
    else:
        w=Path(sys.argv[1]) if len(sys.argv)>1 else here/'prefix'
        p=Path(sys.argv[2]) if len(sys.argv)>2 else here/'standard'
        for line in lines(w,p):print(line,flush=True)

