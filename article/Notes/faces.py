from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from locate import verify, constants, terms, parse
import json
from copy import deepcopy
from flint import ctx
c=json.loads(Path(__file__).with_name('lagboxes.json').read_text())[-1]
p=c['poles']
q=c['box']
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=448
base=verify(p,q,448,146)
for rows in [[(43,1,148),('.001',1),(43,1,148),('1/1000',1)], [('1/1000',1,9001),(43,1,9149)],[(43,1,-8851),('.001',2,-9000)]]:
    b=deepcopy(q)
    if len(rows)==2:
        from fractions import Fraction as Q
        scale=9000 if rows[0][0]=='1/1000' else -9000
        for k,box in b['bounds'].items():
            b['bounds'][k]=[str(Q(x)*Q(2)**scale) for x in box]
    t=verify(rows,b,448,146)
    assert t.keys()==base.keys() and all(t[j].overlaps(base[j]) for j in base)
print("PASS split and duplicate rates; homogeneous amplitude rescaling by powers +9000 and -9000")
K,m,M,poles=constants(terms(parse(p)),q["n"])
for keep in [[],[2],[4]]:
    b=deepcopy(q)
    b['active']=keep
    from locate import ball
    for j in set([2,4])-set(keep):
        bl=b['bounds']
        l,r=bl[str(j-1)],bl[str(j+1)]
        bl[str(j)]=[((ball(x)+ball(y)-M[j])/2).mid().str(102,radius=False) for x,y in zip(l,r)]
    try:verify(p,b,448,146)
    except ValueError as e:print("PASS rejected false subset",keep,str(e)[:120])
    else:raise Exception('invalid support accepted')
