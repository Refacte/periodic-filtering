'''Run from the package. No external packages or floating LP are required.'''
from assembled84 import *
from runs84 import runs,signature,power
from types import SimpleNamespace
from random import Random
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError("The verification programs require Python assertions")

def unit():
    from runs84 import integral
    for a in (2**54+1, -2**54-1, 2**1500+33):
        v=integral(iter([(a,0)]),0,None,88)
        check(v.l==v.r==a)
    print('PASS direct integer and iterator regressions',flush=True)
    g=Random(13);counter=0
    for n in range(1,9):
        for trial in range(48):
            # Include repeated bases, zeros, tiny amplitudes and sign reversals.
            v=[(F(g.randint(-22,22),g.choice([7,2**15])),F(g.randint(0,23),24)) for _ in range(n)]
            N=g.randint(1,60);tol=F(1,g.choice([8,256,2**18]))
            s=runs(v,N,tol)
            assert len(s)<=n and [j for l,r,t in s for j in range(l,r)]==list(range(N))
            a=[sum(c*q**j for c,q in v) for j in range(N)]
            assert all(t*a[j]>=-tol for l,r,t in s for j in range(l,r))
            u=plus(v,0,N,36)
            assert u.l<=sum(max(0,x) for x in a)<=u.r
            counter+=1
    for q in (F(0),F(23,24),F(1),F(4095,4096)):
        for j in range(40):
            t=power(q,j,13)
            assert t.l<=q**j<=t.r
    # This sum changes sign near age 6.93e29. Compare a disjoint pair of
    # directed sign tests at the returned change.
    x=F(1,10**30)
    v=[(1,1-x),(-2,1-2*x)]
    s=signature(v,88)
    assert len(s)==2
    k=s[1][0]
    assert k>10**29
    for j,t in ((k-1,-1),(k,1)):
        assert (t*sumBox(c*power(q,j,300) for c,q in v)).l>0
    # Signed sum is zero. Compute the full norm by doubling the positive tail.
    z=absum(v,88);a=2*integral(v,k,None,120)
    assert z.l<=a.r and a.l<=z.r and z.r-z.l<F(1,1<<84)
    print('PASS',counter,'signed run and clipped finite sums, 160 powers, crossing at',k,flush=True)
    # beta_1=1 for the unit mean bank. K is nonnegative globally with norm 1/2.
    for a,v in [([0],[0,1]),([0,'1/5'],[0,0,1,0])]:
        y,_,_=evaluate(a,1,[(1,1)],v,[],100,16)
        assert y.l<=F(1,2)<=y.r and y.r-y.l<F(1,10**10)
    for a,v in [([0],[0,0]),([0],[1,0]),([0],[0,1,1]),(['1/2',0],[1,0])]:
        try:evaluate(a,1,[(1,1)],v,[])
        except ArithmeticError:pass
        else:raise AssertionError('invalid input accepted')
    # Negative tap at age zero, overlapping opposite signs thereafter.
    # c_j = (1/2)^j-2(1/4)^j has just one negative tap, equal to -1.
    q=[(F(1,2),[F(1)]),(F(1,4),[F(-2)])]
    b=sum(t[0]/(1-r) for r,t in q)
    d=sum(t[0]*(2+r/(1-r))/(1-r) for r,t in q)
    y,charge,_=evaluate([0],3,[(1,1)],[d-b,1-d],q,94,9)
    assert charge.l<=3<=charge.r and charge.r-charge.l<F(1,1<<85)
    print('PASS analytic kernel, rejection and signed tap tests',flush=True)

def decimal(x,up=False,n=12):
    assert x>=0
    t=10**n
    m=-((-x*t)//1) if up else x*t//1
    return str(m//t)+'.'+str(m%t).zfill(n)

def old(name):
    f=Path('cases84',name+'.json')
    a,D,b,now,tail,states,oldL,oldU=json.loads(f.read_text(encoding='utf8'))
    taps=lambda r:[(parse(x),parse(y)) for x,y in r]
    w=SimpleNamespace(now=taps(now),sections=[(parse(q),taps(h)) for q,h in tail])
    n,t=canonical(a,w)
    l=lower(a,D,b,states,198)
    assert l>0
    y,z,calls=evaluate(a,D,b,n,t,190,19,F(1,10**14))
    assert l<=y.r and parse(oldL)<=y.r and y.l<=parse(oldU)
    # Historic endpoints are used solely as a comparison.
    oldgap=parse(oldU)/parse(oldL)-1
    gap=y.r/l-1
    assert gap<oldgap
    print(name,decimal(y.l),decimal(y.r,True),decimal(l),decimal(gap,True),decimal(oldgap,True),calls,flush=True)

if __name__=='__main__':
    unit()
    print('name H_low H_high R_low new_relative_upper historic_relative_upper panels')
    for f in ('integer3','integer6','integer12','integer24','split','bank'):old(f)
    print('PASS six independent rechecks of the assembled rational rules')
