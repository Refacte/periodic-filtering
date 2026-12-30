"""Extra independent checks for the reverse tail bound."""
from fractions import Fraction as Q
from pathlib import Path
from copy import deepcopy
from random import Random
import json
import sys
base=Path(__file__).resolve().parent
sys.path.insert(1,str(base))
from sparsedual import verify,ctx,arb,ball,tail_eliminate
from adapt import propose
from soft import verify as check_corner
if not __debug__:raise RuntimeError("enable assertions")
def margins():
    a=Q('.238');z=Q('.738');D=Q('4.589');C=Q('3.32');K=Q('.45');q=Q('.98')
    assert 4*(a*a+z*z)/Q('.524')>D
    assert 8*(1-z)*z/(q*Q('.476'))<C
    assert C/(D*q+D-C/2)<K
    assert Q(1)/(2*D-C/2)<Q(2,15)
    assert 2*Q(4,5)**41<Q('.00024')
    L=Q(9,4);s=1/L
    assert 2*Q('.24')-Q('.24')**2-(1-s)**2>Q(1,128)
    assert 4/Q('.52')*(Q('.74')*(1-L*Q('.26'))-(L*Q('.76')-1)*(1-(s+Q('.74'))/2)/q)>Q(1,16)
    assert 2*Q('.053')*(Q('.74')-Q('.053')/2)-Q('.26')**2>Q(1,128)
    assert 4*((Q('.74')-Q('.053')/2)*(1-L*Q('.313'))/Q('.447')-Q('.26')*(L-1)/(q*Q('.74')))>Q(1,16)
def eliminate():
    # Synthetic absolute displacements with a true affine bound and true
    # row inequality. Bias sampling towards near-singular pivots and obstacles.
    rng=Random(435)
    count=0
    for i in range(10000):
        a,b,c,d,e,f,g,h,far,obs=[Q(rng.randrange(0,100),64) for _ in range(10)]
        left=min(h,max(Q(4,5)*far,obs))
        right=f*far+g
        paid=max(Q(0),(a+b)*far-c*left-d*right)
        v=(arb(0),ball(a),ball(c));w=(ball(b),arb(0),ball(d))
        u,(F,J)=tail_eliminate(v,w,ball(far+e), (ball(f),ball(g)),ball(paid),ball(obs))
        assert u>=ball(far)
        assert (F*ball(left)+J).upper()>=ball(far)
        count+=int(F>0)
    print('affine checks',count,'active pivots of 10000')
def run():
    ctx.prec=448
    margins();eliminate()
    refs={};rng=Random(10598);cnt=acc=0
    cases=json.loads((base/'sparse.json').read_bytes())
    for i in (1,2,3):
        c=cases[i];k=c['k'];p=c['poles']; b=c['w']['start']
        w=propose(p,k,b,75 if i<3 else 66,0,[k],114,'1e-41')
        o=check_corner(p,k,'1e-12',w,bits=550,steps=201)
        ref=ball(o['depth'])+arb(0,arb(o['radius']).upper())
        print(i,'corner',o['depth'][:27],o['radius'],flush=True)
        for trial in range(10):
            data=deepcopy(c);d=data['w'];n=len(d['heights'])-1
            if trial:
                data['bits']=320;data['steps']=140
                j=rng.randint(5,n)
                d['heights'][j]=Q(d['heights'][j])+Q((-1)**trial,2**rng.choice([2,12,31,81,128]))
                if trial>=6:
                    d['mix']=Q(1,2**rng.choice([1,6,11]))
                if trial in (2,4,7):d['project']=True
            for a,r in [(True,False),(False,True),(True,True)]:
                try:v=verify(**data,accelerated=a,robust=r)
                except ValueError:
                    if not trial:raise
                    print(i,trial,a,r,'inconclusive',flush=True)
                    continue
                seen=ball(v['depth'])+arb(0,arb(v['radius']).upper())
                assert ref.overlaps(seen),(i,trial,a,r,v)
                cnt+=1;acc+=int(v['cut'] is not None)
    assert cnt>=84 and acc>=84
    print('PASS',cnt,'certificates',acc,'tested cuts')
if __name__=='__main__':run()
