"""Regression tests for compressed windows. The numerical proposer is not called."""
from gap import verify_gap,ball,arb,ctx
from copy import deepcopy
import json
from pathlib import Path
if not __debug__:raise RuntimeError('Enable assertions')
ctx.prec=384
cases=json.loads(Path(__file__).with_name('remote.json').read_text())
def go(a,D='0'):
    return verify_gap(a['poles'],a['windows'],D)
def endpoints(q):
    return arb(q['depths'][i])
i=999444760
a,b,c,d=cases
x,y=go(a),go(b)
assert x['required']==y['required']==[i] and not x['unresolved'] and not y['unresolved']
assert endpoints(x).contains(endpoints(y))
assert endpoints(y)>ball('.00068311811370103184') and endpoints(y)<ball('.00068311811370103186')
assert go(a,'.000683118113701')['unresolved']==[i]
assert go(b,'.000683118113701')['required']==[i]
assert go(b,'.000683118113702')['required']==[]
print('PASS constant and affine windows',x['windows'],y['windows'],x['depths'],y['depths'])
z=go(c)
assert z['required']==[1002,i] and z['windows']==[]
assert arb(z['direct'][1002][0])>ball('2e-164') and arb(z['direct'][1002][1])<ball('2.60e-72')
assert go(c,'1e-90')['unresolved']==[1002]
assert go(d,'.0006')['required']==[i] and go(d,'.0007')['required']==[]
print('PASS three poles, two isolated decisions',z)
print('PASS combined local and corner certificates',go(d,'.0006'))
for k in range(6):
    v=deepcopy(b)
    w=v['windows'][0]
    if k==0:w['start']-=1
    if k==1:w['length']=5
    if k==2:w['active']=[2]
    if k==3:w['bounds']['0']=['0','0.01']
    if k==4:v['windows'].append(deepcopy(w))
    if k==5:w['affine']=False
    try:go(v)
    except ValueError:continue
    raise AssertionError(('corruption accepted',k))
print('PASS six malformed or insufficient certificates rejected')
