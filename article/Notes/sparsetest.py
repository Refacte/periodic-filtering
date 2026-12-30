"""Check saved sparse certificates, rejection paths, slope repair and constants."""
from pathlib import Path
from copy import deepcopy
import json
from fractions import Fraction as Q
from sparsedual import verify,ctx,arb,ball,check
from sparsepath import path,averaged
import soft,adapt,guarantee
if not __debug__:raise RuntimeError('enable assertions')
def reject(f,*args,**kw):
    old=ctx.prec
    try:f(*args,**kw)
    except ValueError:
        assert old==ctx.prec
        return
    raise AssertionError("accepted invalid witness or tolerance")
def spans():
    # For quadratics of curvature one, integrate 2|Y| on each strip.
    # Check the one-sided inequality exactly by cubing, including empty sets.
    intervals=[(i,j) for i in range(13) for j in range(i,13)]
    count=equal=0
    for l,r in intervals:
        if r==l:continue
        h=r-l
        for a,b in intervals:
            k=b-a;mu=0;u=v=0
            for j in range(12):
                if (l<=j<r)==(a<=j<b):continue
                mu+=1
                def area(s,t):return abs(6*j*j+6*j+2-3*(s+t)*(2*j+1)+6*s*t)
                u+=area(l,r);v+=area(a,b)
            d=3*h*mu**2
            assert (u+d)**3>=2*d**3
            assert 2*(u+v)>=3*(h+k)*mu**2
            equal+=int(mu>0 and 2*(u+v)==3*(h+k)*mu**2)
            count+=1
    assert equal>0
    return count,equal
def run():
    data=lambda fn:json.loads(Path(__file__).with_name(fn+'.json').read_text(),parse_float=str)
    cases=data('sparse')
    values=[
        ('.000612818858035266833947','2.5e-24'),
        ('.00061282267002807','1.01e-7'),('1.92146e-15','1.831e-17'),
        ('.00068311811370105','6.43e-8'),
        ('.000637376885229044311477','2.8e-24'),
        ('0','2.2e-24'),('1.45e-12','3.01e-11'),('.00068311811370105','1.036e-12')]
    assert len(cases)==9
    for i,(c,(mid,r)) in enumerate(zip(cases,values)):
        for db,ds in [(0,0),(96,27)]:
            d=c|dict(bits=c['bits']+db,steps=c['steps']+ds)
            old=ctx.prec
            v=verify(**d)
            assert ctx.prec==old and v['index']==d['k']
            assert (v['scope']=='half-line')==(i in [1,2,3,7])
            if i not in (5,6):assert v['positive']
            remainder=Q(r)-abs(Q(mid)-Q(v['depth']))
            assert remainder>0
            verify(**d,tol=remainder)
        print(i,v['scope'],v['cells'],mid,r)
    d=cases[0];k=d['k']
    y=adapt.propose(d['poles'],k,0,15,0,[k],83,'1e-39',point='finite')
    assert y==d['w']['heights']
    verify(**d,gap_tol='1.43e-50')
    reject(verify,**d,gap_tol='1e-60')
    reject(verify,**cases[1],gap_tol=1)
    reject(verify,**cases[2],tol='1e-19')
    reject(verify,**(cases[4]|dict(physical=True)),tol='1e-12')
    v=verify(**cases[8])
    assert v['scope']=='half-line'
    print('deliberately loose prefix',v['dual_gap'],v['left'],v['radius'])
    reject(verify,**cases[8],tol=1)
    c=deepcopy(cases[6]);c['w']['project']=False
    assert verify(**c)['negative_slacks']>0
    reject(verify,**c,tol='1e-6')
    for j,patch in [(0,dict(dual=['.5001'])),(0,dict(kept=[2,3])),
                    (0,dict(kept=[])),(0,dict(kept=[2,2])),
                    (0,dict(heights=[1]+y[1:])),(0,dict(heights=y[:-1]+[1])),
                    (0,dict(mix=-1)),(0,dict(right=[2]*15,mix=0)),
                    (0,dict(first=2,mix=0)),(0,dict(right=[1])),
                    (3,dict(first=0)),(8,dict(pairs=5)),(8,dict(kept=[11]))]:
        c=deepcopy(cases[j]);c['w'].update(patch)
        reject(verify,**c)
    c=deepcopy(cases[1]);c['k']=4;c['w']['kept']=[4]
    reject(verify,**c)
    alias=data('adaptive')
    soft.verify(**(alias[15]|dict(tol='3.561e-10')),strengthened=True)
    for j in [0,1,13,14,16]:soft.verify(**alias[j],strengthened=True)
    assert guarantee.record([(2,1,-15000)],2,Q(1,8))['cells']==13
    assert guarantee.record([(2,'1e-5000')],2,'0.125')['cells']==13
    assert guarantee.record([(2,1)],1,Q(1,10**5000))['depth']=='0'
    box=((0,1),(0,1))
    for n in [3,4,100]:
        u=[Q(0)]*(n+1);u[2]=Q(1,64)
        p,q=path([box]*n,u,bits=83)
        for j in range(n):
            assert (p[j]+q[j])**2<=4*min(p[j],q[j])
            if j:assert p[j]+q[j-1]==1+2*u[j]-u[j-1]-u[j+1]
    reject(path,[((0,0),(1,1))],[0,0])
    for b,t in [(0,3),(1,4)]:
        x,v=averaged([(2,1)],2,b,t,[2-b],5)
        verify([(2,1)],2,x,gap_tol=8)
    print('PASS 9 sparse records, 8 refined checks, both starts, rejection and exact span checks',spans())
if __name__=='__main__':run()
