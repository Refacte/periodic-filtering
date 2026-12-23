'''Standard-library replay. Check the proposed prices and states, and compare
with the separate rational-polygon route. All displayed bounds are outward.'''
from pathlib import Path
from compressed85 import *
from polygon85 import direct,rationalize
from verify84 import decimal
import json,sys

if not __debug__: raise RuntimeError('Enable assertions')

def fmt(x,up=False,n=12):return decimal(x,up,n)
def stress():
    check(mesh([4],2,K=5)==([0,1,5],[5]))
    r=F(1,2**480)
    check(velocity([(F(1,2),F(1,10**100)),(F(1,2),F(10000))],15,4)==0)
    check(abs(velocity([(r,F(1,10)),(1-r,F(10000))],15,4)+F(1,160))<=F(1,2**64))
    print('PASS integer mesh and both extreme velocity regressions',flush=True)
    for d in (0,'1/16',1):
        for l in (F(1,3),F(2),F(7)):
            z=dict(k=2,D=d,bank=[(1,l)],states=[[0,0]]*8,heights=[[0]*11,[0]*4])
            # Direct linear interpolation has a known exact norm.
            r=swift(box(l),240)
            value=(1+r)/(2*l*(1-r))-1/l**2
            for method in ('scaled','original'):
                y=certify(z,method,K=7,depth=9)
                check(y['Hlower']<=value.l<=value.r<=y['Hupper'])
    print('PASS 18 independent analytic interpolation checks',flush=True)
    bad=json.loads(Path('cases85/mild.json').read_text())
    for field,new in [('D',-1),('k',0),('bank',[(1,0)]),('heights',[[1,2]]),('states',[[0,0]]),('LP',dict(prices=[0]))]:
        try:certify({**bad,field:new},depth=3,K=4)
        except ArithmeticError:continue
        raise ArithmeticError(field)
    print('PASS malformed proposals rejected',flush=True)
    z=dict(k=4,D='1/2',bank=[['1/2','1e-5'],['1/2','2e-5']],states=[[0,0]]*16,
           heights=[[0]*21,[0]*6,[0,'3e-6',0,0,0,0]])
    now,t,E,p=rationalize(z)
    y,err,_=direct(z,depth=12)
    for u in (40,100,160):
        r=certify(z,K=u)
        check(r['Hlower']<=y.r+err and y.l-err<=r['Hupper']<r['unmixed']*F(51,100))
        print('cancellation',u,'interval',fmt(r['Hlower']),fmt(r['Hupper'],True),
              'separate upper',fmt(r['unmixed'],True),flush=True)
    z['heights'][0][2]='-1/2'
    r=certify(z,K=12,depth=9)
    check(r['prefix_negative'].l>0)
    y,e,_=direct(z,depth=10)
    check(r['Hlower']<=y.r+e and y.l-e<=r['Hupper'])
    print('PASS signed penalty above the width cap',flush=True)

def row(name,original=False):
    data=json.loads(Path('cases85',name+'.json').read_text())
    mode='original' if original else 'scaled'
    out=certify(data,mode)
    k=data['k'];n=len(data['bank'])
    check(original or out['bins']<=n*(max(40,2*k*k)-1))
    _,_,e,_=rationalize(data)
    check(e<F(1,10**50))
    print(name,mode,out['bins'],out['horizon'],fmt(out['Rlower']),fmt(out['Hlower']),
          fmt(out['Hupper'],True),fmt(out['prefix_gap'],True),
          fmt((out['Hupper']+e)/out['Rlower']-1,True),flush=True)
    return out

def cross(name):
    z=json.loads(Path('cases85',name+'.json').read_text())
    u=certify(z);y,e,n=direct(z)
    check(y.r+e>=u['Hlower'] and y.l-e<=u['Hupper'] and y.r>=u['Rlower'])
    print(name,n,fmt(y.l),fmt(y.r,True),fmt((u['Hupper']+e)/u['Rlower']-1,True),flush=True)

if __name__=='__main__':
    args=sys.argv[1:]
    names=['mild','mild8','wide','three','deep','near','stiff']
    if args==['cross']:
        print('case panels rational_H_low rational_H_high transfer_excess_upper')
        for name in names:cross(name)
        print('PASS seven rational polygon cross-checks')
    elif args==['original']:
        print('case method bins horizon R_low H_low H_high prefix_gap transfer_excess_upper')
        for name in names:
            y=row(name,True);v=certify(json.loads(Path('cases85',name+'.json').read_text()))
            check(y['Hlower']<=v['Hupper'] and v['Hlower']<=y['Hupper'])
        print('PASS both meshes overlap on all seven rules')
    else:
        check(not args)
        stress()
        print('case method bins horizon R_low H_low H_high prefix_gap transfer_excess_upper')
        for name in names:row(name)
        print('PASS seven compressed banks and all transfer errors below 1e-50')
