"""Run the adaptive and independent acceptance regressions with assertions on."""
from pathlib import Path
from copy import deepcopy
from soft import verify,ball,ctx
from adapt import attempt
from guarantee import record,dimension,guaranteed
from cuts import minimize,finite
from fractions import Fraction as Q
import json
if not __debug__:raise RuntimeError('enable assertions')
def run():
    cases=json.loads(Path(__file__).with_name('adaptive.json').read_text(),parse_float=str)
    assert len(cases)==17
    for i,c in enumerate(cases):
        old=ctx.prec
        v=verify(**c)
        assert ctx.prec==old
        if i==10:assert v['zero']
        elif i==15:assert v['soft']==[['slack',2]] and not v['zero'] and not v['positive']
        else:assert v['positive'] and not v['soft']
        print(i,c['k'],v['cells'],v['method'],v['radius'],v['depth'][:27])
    for i,center,radius in [(0,'.000683118113010','7.15e-9'),(1,'.000606985360805','9.10e-9'),
                            (13,'.0006069853614212','5.50e-13'),(14,'.00068311811370104','2.48e-16'),
                            (15,'0','1.425e-9'),(16,'1.92145e-15','5e-20')]:
        rv=verify(**cases[i])
        rem=Q(radius)-abs(Q(center)-Q(rv['depth']))
        assert rem>0
        verify(**(cases[i]|{'tol':str(rem)}))
    assert cases[15]['poles']==cases[16]['poles']
    for i in [0,1,13,14,15,16]:
        c=cases[i];v=verify(**(c|{'bits':c.get('bits',384)+100,'steps':c.get('steps',144)+25}))
        if i==16:
            assert abs(Q(v['depth'])-Q('1.92146e-15'))<Q('1e-20')
            verify(**(c|{'tol':'3e-20'}))
        if i==1:assert v['pairs']==12 and v['cells']==44
        if i==13:
            assert v['pairs']==28 and v['cells']==92
            assert abs(Q(v['depth'])-Q('.00060698536142'))<Q('1e-14')
            verify(**(c|{'tol':'5.50e-13'}))
        if i==14:
            assert v['cells']==34 and abs(Q(v['depth'])-Q('.000683118113701'))<Q('1e-16')
            verify(**(c|{'tol':'2.46e-16'}))
    for i in range(10):
        c=deepcopy(cases[1])
        w=c['w']
        if i==0:w['start']+=1
        if i==1:w['pairs']+=2
        if i==2:w['bounds']['0'].reverse()
        if i==3:w['active']+=[w['active'][0]]
        if i==4:w['length']-=1
        if i==5:w['bounds']['0']=['-20','-10']
        if i==6:c['tol']='1e-16'
        if i==7:c['poles'][1][1]=-1
        if i==8:c=deepcopy(cases[15]);c['tol']='1e-12'
        if i==9:c['bits']=16;c['steps']=2
        try:verify(**c)
        except (ValueError,ArithmeticError):pass
        else:raise AssertionError(i)
    for i in [0,1,10]:
        c=cases[i]
        v,w,h=attempt(c['poles'],c['k'],c['tol'],levels=2)
        assert verify(**w)==v and len(h)>1
        assert v['method']==verify(**c)['method'] and v['zero']==(i==10)
    p=[['.001',1],[43,1,62000000000],[500,1,62000659971]]
    out,_,_=attempt(p,1002,levels=0)
    assert out['method']=='drop' and out['positive'] and not out['zero']
    assert attempt([[1,1]],102,levels=0)[0]['method']=='screen'
    for i in list(range(257))+[512,1024,4096]:
        r,T,H=dimension(i)
        assert T%2==1 and T>=505*(3*i+13)+334 and H==T+4+2*r
        assert 72*4800**2*10**12*2**(4*i+12)*3**r<=5**r
    assert dimension(20)==(221,37199,37645)
    assert 1+Q(500,499)>2 and Q(102,100)**330*Q(15,10000)>1
    assert Q(1,2994)<Q('.225')*Q('.0015') and Q('1.025')*Q('.998')>Q('1.02')
    assert Q('.0015')+Q(1,2994)<Q('.002')
    assert 8*Q(1,10**12)<Q('.997')*Q('.001')**3
    for j in [0,1]:
        t=finite([[2,1]],j,3,[2-j],'1/32')
        assert 0<t['queries']<=t['limit'] and t['upper']<Q(1,25)
    for d in (2,3,5):
        target=[Q(1,4*(i+1)) for i in range(d)]
        def oracle(x):
            v=[a-b for a,b in zip(x,target)]
            return sum(map(abs,v)),[Q((a>0)-(a<0)) for a in v]
        z=minimize(d,2,d,Q(1,1024),oracle)
        assert oracle(z['x'])[0]<=Q(1,1024)
    p=[('3.5','1e-5'),(17,1)]
    assert record(p,2,'1/8')['cells']==9
    assert guaranteed(p,3,'1/8',0)['depth']=='0'
    try:guaranteed(p,2,'1/8',8)
    except ValueError:pass
    else:raise AssertionError('allocation limit ignored')
    print('PASS 17 certificates, six higher precision checks, ten corruptions, three Newton regenerations, drop and screen, 260 budgets, five cutting-plane tests and record guards')
if __name__=='__main__':run()
