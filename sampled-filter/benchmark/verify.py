"""Certify shifted risks for exact-height designs, using only Arb and Python.
No floating optimizer is called. Input decimals represent the binary64
numbers obtained by Python JSON parsing, then lifted exactly to rationals.
"""
from pathlib import Path
import json, math, sys
from flint import arb, ctx
from cases import *

if not __debug__:raise RuntimeError('Assertions must be enabled')
ctx.prec=180

def A(x):
    if type(x) is arb:return x
    r=F(x)
    return arb(r.numerator)/r.denominator

def measure(a,j):
    b,c=divmod(j,len(a))
    return b+a[c]

def lower(a,rates,D,source):
    # A compactly supported witness. Projection to the exact box,
    # then one common positive contraction for the edge constraints.
    z=[max(-D,min(F(0),F(u))) for u in source['z']]
    v=list(map(F,source['v']))
    assert len(z)==len(v)>1 and z[-1]==v[-1]==0
    t=F(1)
    for j in range(len(z)-1):
        h=measure(a,j+1)-measure(a,j)
        speed=v[j+1]-v[j];d=z[j+1]-z[j]-h*(v[j+1]+v[j])/2
        t=max(t,(speed**2+4*abs(d))/h**2)
    t+=F(1,10**15)
    z=[s/t for s in z];v=[s/t for s in v]
    assert all(-D<=s<=0 for s in z)
    total=arb(0)
    for j in range(len(z)-1):
        x=measure(a,j);h=measure(a,j+1)-x
        m=(h+v[j]-v[j+1])/2
        assert 0<m<h
        center=(z[j+1]-z[j]-v[j]*h-h*h/2+2*h*m)/(2*m)
        left=center-m/2;right=center+m/2
        assert 0<=left<right<=h
        assert v[j]+h-2*(right-left)==v[j+1]
        assert z[j]+h*v[j]+h*h/2-((h-left)**2-(h-right)**2)==z[j+1]
        for rate in rates:
            L=A(rate);w=(-L*A(x)).exp()/len(rates)
            end=(-L*A(h)).exp()
            W=w*(1-end);U=w*((1-end)/L-end*A(h))
            def area(s):
                y=L*A(h-s)
                return w*((-L*A(s)).exp()-end*(1+y+y*y/2))/(L*L)
            total+=W*A(z[j])+U*A(v[j])+area(0)-2*(area(left)-area(right))
    assert total>0
    return total,t

def septic(u):
    u=min(F(1),max(F(0),u))
    return u**4*(35-84*u+70*u*u-20*u**3)

def hat_series(L,k):
    # Exact exponential-polynomial moments enclosed in Arb.
    rate=A(L)
    e=(-rate).exp()
    J=[1-e]
    for m in range(1,9):
        J.append(m*J[-1]/rate-e)
    def moment(a):
        # Integral against the left and right hats of [a,a+1].
        if a<4*k:return arb(0),arb(0)
        if a>=5*k:W=J[0];U=J[1]
        else:
            x=a-4*k
            q=[sum(F(b*math.comb(m,j)*x**(m-j),k**m)
                   for b,m in [(35,4),(-84,5),(70,6),(-20,7)] if j<=m) for j in range(8)]
            W=sum(A(b)*J[j] for j,b in enumerate(q))
            U=sum(A(b)*J[j+1] for j,b in enumerate(q))
        r=(-rate*a).exp()
        return r*(W-U),r*U
    gaps=[moment(i) for i in range(5*k+4)]
    return [gaps[j][0]+gaps[j-1][1] for j in range(1,5*k+4)]

def capped(L,k):
    # M[j-1] is the full moment of the j-th hat for unit gain.
    M=hat_series(L,k);R=[arb(0)]*(4*k+1)
    end=5*k+2
    for j in range(4*k+1,end+1):
        base=A(F(3,32)*L*septic(F(j-4*k,k)))*(-A(L)*j).exp()
        t=base.min(M[j-2]/2).min(M[j]/2)
        assert t>=0
        R.append(t)
    q=(-A(L)).exp()
    for j in range(end+1,STOP+1):
        R.append(q*R[-1])
    assert len(R)==STOP+1
    C=(q+1/q-2)/A(L)
    expected=A(F(3,32)*L).min(q*C/2).min(C/(2*q))
    assert (R[end]-expected*(-A(L)*end).exp()).contains(0)
    return R



def knots(a,rates,record,label):
    # Node prices and upper bound on the absolute sum of heights at lags >= STOP.
    m=len(a);n=m*STOP
    Q=[arb(0) for i in range(n+1)]
    tail=arb(0)
    def price(row,size):
        t=list(map(A,row['Q']))
        assert len(t)==size+1 and t[0]==t[-1]==0
        return t
    if label=='linear':return Q,tail
    if label=='ref':
        length=(len(record['ref']['z'])-1)
        assert 1<length<n
        Q[:length+1]=price(record['ref'],length)
        return Q,tail
    if label=='shape':
        # Unit-density knot shape, with the exact physical exponential factors.
        g=[F(3,32)] if m==1 else [F(v,3200) for v in (63,35,63)]
        assert m==len(g)
        for L in map(A,rates):
            for i in range(1,n+1):
                Q[i]+=A(g[i%m])*L*(-L*A(measure(a,i))).exp()/len(rates)
            tail+=sum(map(A,g))*L*(-L*STOP).exp()/(1-(-L).exp())/len(rates)
        return Q,tail
    B=int(label[1:]);k=B//8
    assert B in budgets(a) and STOP%B==0
    rows=record['S'+str(B)] if label.startswith('C') else record[label]
    if label.startswith('C'):
        assert m==1 and 5*k+2<=B
        Q[:5*k+1]=price(rows,5*k)
        for r in rates:
            v=capped(r,k)
            for i,t in enumerate(v):
                Q[i]+=t/len(rates)
            tail+=v[-1]/len(rates)/(1-(-A(r)).exp())
        return Q,tail
    if label.startswith('D'):
        assert len(rows)==1+len(rates)
        u=B*m
        Q[:u+1]=price(rows[0],u)
        for row,L in zip(rows[1:],map(A,rates)):
            values=price(row,u)
            for i in range(u,n,u):
                q=(-L*(i//m)).exp()/len(rates)
                for j,s in enumerate(values):Q[i+j]+=q*s
            tail+=sum(abs(t) for t in values)*(-L*STOP).exp()/len(rates)/(1-(-L*B).exp())
        return Q,tail
    if label.startswith('O'):
        assert len(rows)==1+len(rates) and 5*k+1<B
        Q[:5*k*m+1]=price(rows[0],5*k*m)
        for row,L in zip(rows[1:],map(A,rates)):
            values=price(row,(k+1)*m)
            q=(-L).exp()
            for j in range(m):
                V=arb(0)
                for d in range(4*k,STOP+1):
                    l=(d-4*k)*m+j
                    V=q*V+(values[l] if l<len(values) else 0)
                    if d*m+j<=n:Q[d*m+j]+=V/len(rates)
                tail+=abs(V)/len(rates)/(1-q)
        return Q,tail
    assert label.startswith('S') and m==1 and 4*k+10<=B
    Q[:5*k+1]=price(rows,5*k)
    for L in rates:
        if L>F(1,8):continue
        c=A(F(3,32)*L/len(rates))
        for j in range(4*k+10,n+1):
            u=min(F(1),F(j-4*k,k))
            chi=u**4*(35-84*u+70*u*u-20*u**3)
            Q[j]+=c*A(chi)*(-A(L)*j).exp()
        tail+=c*(-A(L)*STOP).exp()/(1-(-A(L)).exp())
    return Q,tail

def cuts(h,left,slope,terms):
    # Float branch proposals only. All integrals and bounds are checked in Arb.
    lo=0.;hi=float(h);p=float(left);v=float(slope)
    data=[(float(w),float(L)) for w,L in terms]
    def fun(t):
        return p+v*t+sum(w/L*(math.expm1(-L*t)+L*t) for w,L in data)
    def deriv(t):
        return v-sum(w*math.expm1(-L*t) for w,L in data)
    def zero(f,a,b):
        sign=f(a)>0
        for _ in range(45):
            mid=(a+b)*.5
            if (f(mid)>0)==sign:a=mid
            else:b=mid
        return (a+b)*.5
    init=[lo,hi]
    if deriv(lo)<0<deriv(hi):init.insert(1,zero(deriv,lo,hi))
    result=[F(0)]
    for u,w in zip(init,init[1:]):
        if fun(u)*fun(w)<0:result.append(F(zero(fun,u,w)))
        result.append(F(w))
    return sorted(set([x for x in result if 0<=x<h]+[h]))

def cell(h,left,right,terms):
    # K(t) = left + s t + sum w*((exp(-L t)-1)/L + t).
    end=[(-L*A(h)).exp() for w,L in terms]
    slope=(right-left-sum(w*(A(h)+(e-1)/L) for (w,L),e in zip(terms,end)))/A(h)
    def knot(t):
        u=A(t)
        E=[(-L*u).exp() for w,L in terms]
        val=left+slope*u+sum(w*(u+(e-1)/L) for (w,L),e in zip(terms,E))
        deriv=slope+sum(w*(1-e) for (w,L),e in zip(terms,E))
        area=left*u+slope*u*u/2+sum(w*((1-e)/L/L-u/L+u*u/2) for (w,L),e in zip(terms,E))
        return val,deriv,area
    low=high=arb(0)
    parts=cuts(h,left,slope,terms)
    assert parts[0]==0 and parts[-1]==h
    x,d,I=knot(0)
    for a,b in zip(parts,parts[1:]):
        y,e,J=knot(b);w=A(b-a)
        # Chord majorant, endpoint tangent minorants, absolute signed integral.
        plus=x.max(y).max(0)
        minus=(-x).max(-x-w*d).min((-y).max(-y+w*e)).max(0)
        low+=abs(J-I)
        high+=abs(J-I)+2*w*plus.min(minus)
        x,d,I=y,e,J
    assert (x-right).contains(0)
    return slope,d,low,high

def risk(a,rates,D,Q,tail):
    m=len(a);n=m*STOP
    assert len(Q)==n+1 and Q[0]==0
    last=low=high=noise=arb(0)
    hmin=min(measure(a,j+1)-measure(a,j) for j in range(m))
    for j in range(n):
        x=measure(a,j)
        h=measure(a,j+1)-x
        terms=[((-A(r*x)).exp()/len(rates),A(r)) for r in rates]
        s,d,l,u=cell(h,Q[j],Q[j+1],terms)
        beta=last-s
        noise+=A(D)*(-beta).max(0)
        low+=l;high+=u;last=d
    reserve=sum((-A(r)*STOP).exp() for r in rates)/len(rates)
    remainder=tail+reserve/8+A(D)*(abs(Q[n-1])+4*tail)/A(hmin)
    return (low+noise).lower(),(high+noise+remainder).upper(),noise,remainder


def decimal(x,up=False,n=17):
    s=10**n
    if up:y=(x*s).upper().ceil()
    else:y=(x*s).lower().floor()
    k=int(y.unique_fmpz())
    assert k>=0
    return str(k//s)+'.'+str(k%s).zfill(n)

def labels(a):
    yield from ['ref','linear','shape']
    for b in budgets(a):
        yield from ('D'+str(b),'O'+str(b))
        if len(a)==1:
            yield 'C'+str(b)
            if b>=24:yield 'S'+str(b)

def interpolation(a,rates):
    # Independent check of the full-history linear interpolation cost.
    value=arb(0)
    for j in range(len(a)):
        h=A(measure(a,j+1)-a[j])
        for r in rates:
            l=A(r);e=(-l*h).exp()
            u=(1-e)/l-h*e
            v=2*u/l-h*h*e
            value+=(h*u-v)*(-l*A(a[j])).exp()/(2*len(rates)*(1-(-l).exp()))
    return value

def results(folder,name):
    a,rates,D=settings(name)
    rec=json.loads((folder/(name+'.json')).read_text(encoding='ascii'))
    assert rec['name']==name
    assert len(rec['ref']['z'])==len(a)*(REF*2 if min(rates)<F(1,8) else REF)+1
    low,scale=lower(a,rates,D,rec['ref'])
    low=low.lower()
    aivs={}
    for key in labels(a):
        Q,tail=knots(a,rates,rec,key)
        aivs[key]=risk(a,rates,D,Q,tail)
    L,U,_,_=aivs['linear']
    analytic=interpolation(a,rates)
    assert L<=analytic and analytic<=U
    upper=min(v[1] for v in aivs.values())
    assert upper>=low>0
    for key,(l,u,noise,rem) in aivs.items():
        assert 0<l<=u and u-l<A(F(1,10**11))
        lo=(l/upper-1).max(0)
        hi=(u/low-1).max(0)
        yield [name,key,decimal(l),decimal(u,True),decimal(low),decimal(upper,True),
               decimal(lo),decimal(hi,True),decimal(noise.max(0)),decimal((noise+rem).max(0),True),
               decimal(rem.max(0),True)]
def full(folder,names):
    yield 'case,rule,H_lo,H_hi,R_lo,R_hi,excess_lo,excess_hi,noise_lo,noise_hi,tail_upper'
    for name in names:
        for row in results(folder,name):
            yield ','.join(row)

if __name__=='__main__':
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/'standard'
    for row in full(folder,sys.argv[2:] or CASES):
        print(row,flush=True)

