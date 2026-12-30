"""Regressions for the eleventh supplement. Run with assertions enabled."""
import json
from pathlib import Path
from copy import deepcopy
from fractions import Fraction as Q
from sparsedual import ctx,arb,verify,ball
from windowfit import search
from aggregate import solve
from sparsepath import averaged
if not __debug__:raise RuntimeError("enable assertions")

def reject(f):
    try:f()
    except ValueError:return
    raise AssertionError("invalid input passed")

def run():
    ctx.prec=620
    rec=json.loads(Path(__file__).with_name('windows.json').read_bytes())
    seen=[]
    for c,limit in zip(rec,['3e-15','6e-22','3e-14','8.2e-15','5.1e-22','1e-11'],strict=True):
        z=verify(**c)
        print(z['index'],z['cells'],z['depth'][:28],z['radius'],z['cut'],flush=True)
        assert arb(z['radius'])<ball(limit)
        v=verify(**(c|dict(bits=c['bits']+155,steps=c['steps']+48)))
        def interval(t):return ball(t['depth'])+arb(0,arb(t['radius']).upper())
        seen.append(interval(z))
        assert seen[-1].overlaps(interval(v))
    assert seen[3].contains(seen[4]) and seen[1]>0
    c=rec[3]
    for item in ('pairs','bounds','last','mode','radius','first'):
        d=deepcopy(c);w=d['w'];p=w['probe']
        if item=='pairs':p['pairs']+=1
        if item=='bounds':p['bounds'][0].reverse()
        if item=='last':w['heights'][0]='1e102'
        if item=='mode':d['physical']=False
        if item=='radius':d['tol']='1e-60'
        if item=='first':w['first']=1
        reject(lambda:verify(**d))
    reject(lambda:search(c['poles'],c['k'],c['tol'],maxcells=1))
    z,_,log=search(c['poles'],c['k'],c['tol'])
    assert interval(z).overlaps(seen[4])
    print('widths',[x[0] for x in log])
    for p,k,b,n,C in [([(2,1)],2,0,3,[2]),([(2,1)],2,1,4,[1,3]),([(4,10),('0.05',1)],2,0,5,[2,4])]:
        for a,T in [(False,8),(True,32),(True,128)]:
            w,v,m=solve(p,k,b,n,C,T,1,adaptive=a)
            print('aggregate',b,n,T,m['trials'],v['dual_gap'],m['cap'])
            assert arb(v['dual_gap'])<arb(m['cap'])
            if T==128:assert arb(v['dual_gap'])<ball('0.0005')
            verify(p,k,w,bits=480,steps=181,gap_tol=Q(str(arb(m['cap']).upper().str(8,radius=False)))*2)
    print('PASS windows, higher precision, rejection, search, finite aggregate')
if __name__=='__main__':run()
