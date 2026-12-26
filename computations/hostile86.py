'''Regression checks of critical signs and detection of corrupted certificates.'''
from classify86 import verify
from pathlib import Path
from copy import deepcopy
import json
def require(x):
    if not x:raise ArithmeticError('test failure')
for name,neg in [('extra48000',[]),('extra64000',[2]),('high13',[4]),('high17',[]),
                 ('high21',[6]),('high25',[]),('high29',[8])]:
    d=json.loads(Path('signs86',name+'.json').read_text())
    ans=verify(d)[-1]
    require([v[0] for v in ans if v[-1]=='negative']==neg)
    if name=='extra48000':require(ans and ans[0][1] and ans[0][-1]=='positive')
print('PASS 7 full sign patterns, including a negative height with a positive tap')
def bad(fn):
    y=deepcopy(d)
    fn(y)
    try:verify(y)
    except (ArithmeticError,ValueError,RuntimeError):return
    raise AssertionError("unexpected acceptance")
def change(k,i,s):bad(lambda z:z['rows'][k]['q'].__setitem__(i,s))
for k in (0,1):
    for i in (0,1,7,-1):change(k,i,'1')
    bad(lambda z:z['rows'][k]['roots'].__setitem__(0,['0','1']))
    bad(lambda z:z['rows'][k]['roots'].__setitem__(3,['1/2','1/2']))
    bad(lambda z:z['rows'][k]['roots'].__setitem__(5,['0','1/3']))
    bad(lambda z:z['rows'][k]['roots'].pop())
for field,val in [('ratio',-1),('ratio',10**21),('ratio',10**80),('slow',0),('fast',1)]:
    bad(lambda z:z.__setitem__(field,val))
bad(lambda z:z['rows'].reverse())
print("PASS 22 rejection checks")