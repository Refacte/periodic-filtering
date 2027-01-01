"""Realize stored height proposals as explicit full-history affine-exact filters.

This second check constructs taps from physical hat integrals. It keeps one
initial segment and two independent geometric tails, using B-step shifts
for hard blocks and one-step shifts for every other rule.
"""
import sys
from pathlib import Path
import json
import verify as V
from verify import A,arb,settings,measure,labels,CASES
if not __debug__:raise RuntimeError('Assertions must be enabled')

def hardware(a,key,r):
    # Number of individual samples in prefix, shift expressed in periods.
    m=len(a)
    if key=='ref':return len(r['ref']['z']),1
    if key=='shape':return m+1,1
    if key=='linear':return m+1,1
    B=int(key[1:]); k=B//8
    if key[0]=='D':return m*B+1,B
    if key[0]=='O':return (5*k+1)*m+1,1
    if key[0]=='C':return 5*k+3,1
    if key[0]=='S':return 1+max(5*k,4*k+10),1
    raise ValueError(key)

def build(a,rates,record,key):
    m=len(a);assert len(rates)==2
    n,period=hardware(a,key,record)
    step=period*m
    length=n+3*step
    # Extra periods for independent recurrence comparisons.
    was=V.STOP
    try:
        V.STOP=1280
        Q,_=V.knots(a,rates,record,key)
    finally: V.STOP=was
    assert length<len(Q)
    L=list(map(A,rates))
    taps=[]
    for j in range(length):
        x=A(measure(a,j))
        gap=A(measure(a,j+1))-x
        if j:
            h=x-A(measure(a,j-1))
            weights=[((h*l).exp()-1)/(h*l) for l in L]
            adj=(Q[j]-Q[j-1])/h
        else: weights=[arb(1)]*2;adj=0
        mass=sum((-x*l).exp()*(w-(1-(-gap*l).exp())/(gap*l)) for l,w in zip(L,weights))/2
        taps.append(mass+adj+(Q[j]-Q[j+1])/gap)
    r,s=[(-l*period).exp() for l in L]
    assert 0<s<r<1
    g1=[];g2=[]
    for j in range(n,n+step):
        u=(taps[j+step]-s*taps[j])/(r-s)
        v=(r*taps[j]-taps[j+step])/(r-s)
        g1.append(u);g2.append(v)
        assert (taps[j+2*step]-u*r*r-v*s*s).contains(0)
    mass=sum(taps[:n])
    first=sum(A(measure(a,j))*x for j,x in enumerate(taps[:n]))
    for q,g in ((r,g1),(s,g2)):
        mass+=sum(g)/(1-q)
        first+=sum(x*(A(measure(a,n+j))+period*q/(1-q)) for j,x in enumerate(g))/(1-q)
    for err in (mass-1,first-sum(1/l for l in L)/2):
        assert err.contains(0) and err.abs_upper()<arb('1e-20')
    return taps[:n],[(r,g1),(s,g2)],period

def update(period,history,prefix,tails,delayed):
    """history(i) addresses observation i in order of increasing lag.
    delayed[i] is section i's state exactly 'period' queries earlier.
    Full-history initialization is assumed.
    """
    assert period>0 and len(delayed)==2
    y=sum(x*history(j) for j,x in enumerate(prefix))
    assert all(len(g)<=len(prefix) for _,g in tails)
    state=[q*old+sum(x*history(len(prefix)-len(g)+j) for j,x in enumerate(g))
           for old,(q,g) in zip(delayed,tails)]
    return y+sum(delayed),state

def run(folder,names):
    count=0
    print('case,rule,input_samples,delayed_scalars,mults,adds')
    for name in names:
        a,rates,_=settings(name)
        record=json.loads((folder/(name+'.json')).read_text(encoding='ascii'))
        for key in labels(a):
            prefix,tails,period=build(a,rates,record,key)
            n=len(prefix);step=period*len(a)
            # Independent constant-input recursion check from the steady state.
            repeated=[sum(g)/(1-q) for q,g in tails]
            y,state=update(period,lambda _:1,prefix,tails,repeated)
            assert (y-1).contains(0) and all((x-z).contains(0) for x,z in zip(state,repeated))
            count+=1
            print(name,key,n,2*period,n+2*step+2,n+2*step+1,sep=',')
    if names==CASES:assert count==102
if __name__=='__main__':
    root=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/'standard'
    run(root,sys.argv[2:] or CASES)

