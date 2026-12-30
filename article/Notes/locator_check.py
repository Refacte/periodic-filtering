"""Replay the rigorous certificates. No numerical optimizer is called."""
from pathlib import Path
import json
from copy import deepcopy
from locate import screen,verify,locate,ball
from flint import ctx, arb
if not __debug__:raise RuntimeError('Enable assertions')
cases=json.loads(Path(__file__).with_name('lagboxes.json').read_text('utf8'))
assert len(cases)==11
known=['.000612823','.000632945','.000654930','.000683609','.000683968','.000683116',
       '.000556107','.000150957',None,'.000547266']
for i,data in enumerate(cases[:-1]):
    p,q=data['poles'],data['box']
    v=verify(p,q)
    if i==8:assert v=={} and screen(p)['candidates']==[2]
    else:
        assert list(v)==[2] and abs(v[2]-ball(known[i]))<ball('2e-9')
    print('PASS bank',i+1,'screened',screen(p)['candidates'],'positive',v)
p,q=cases[-1]['poles'],cases[-1]['box']
def at(D):
    w=locate(p,D,q,bits=384,steps=135)
    print('width',D,'active',w['required'],'unresolved',w['unresolved'])
    return w['required'],w['unresolved']
v=verify(p,q,384,135)
assert set(v)=={2,4}
assert v[2]>ball('2.397837e-17') and v[2]<ball('2.397839e-17')
assert v[4]>ball('.000494872760') and v[4]<ball('.000494872763')
print('PASS simultaneous',v)
assert at('1e-17')==([2,4],[])
assert at('1e-16')==([4],[])
assert at('.0005')==([],[])
# A decimal strictly inside the certified enclosure. Do not force an answer.
g=v[2].mid().str(28,radius=False)
assert at(g)==([4],[2])
for k in range(4):
    bad=deepcopy(q)
    if k==0:bad['bounds']['1'].reverse()
    if k==1:bad['active']=[2,3]
    if k==2:bad['n']=6
    if k==3:bad['bounds']['5']=['.32','.33']
    try:verify(p,bad,384,135)
    except ValueError:continue
    raise AssertionError('corrupted box accepted')
print('PASS four corrupted boxes rejected')
# This stress test is for screening alone. It does not claim a positive depth.
far=[('0.001',1),(43,1,62000000000)]
s=screen(far)
print('PASS remote screening',s)
assert s['cuts'][0]>900000000 and len(s['raw'])<=4 and s['comparisons']<=65 and s['candidates']
assert screen([(1,1),(1,3)])['raw']==[]
# Compare with a direct necessary ratio test over a short record.
for k in range(1,27):
    p=[('0.125',1),(9,3,k*12),(24,5,k*17),(72,1,k*21)]
    s=screen(p)
    from locate import terms,parse
    old=ctx.prec
    ctx.prec=192
    t=terms(parse(p))
    m=[sum(c*(-r*j).exp() for r,_,c in t) for j in range(66)]
    R=[None]+[m[j-1]/m[j] for j in range(1,len(m))]
    for j in range(2,65):
        z=R[2 if j==3 else max(1,j-2)]
        if z>2400 and z>30*R[j+1]: assert j in s['candidates']
    assert len(s['raw'])<=12
    ctx.prec=old
print('PASS 26 independent four-pole prefix scans')

