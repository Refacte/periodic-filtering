'''Sanity tests. All mutations operate on fresh local copies in memory.
Run python -B -S attack93.py. This cannot replace line-by-line review.'''
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
from copy import deepcopy
import json
from finite93 import at,read,R,need,winner,gap
here=Path(__file__).parent
s=(here/'jet93.py').read_text(encoding='utf8')
def module(src):
    ns={'__name__':'__main__'}
    out=StringIO()
    with redirect_stdout(out):exec(compile(src,'jet93.py','exec'),ns)
    return out.getvalue().splitlines()
need(module(s)==(here/'jet93.log').read_text().splitlines())
for case,f,g in [
    ('orbit inverse','-2*beta*y','-beta*y'),
    ('quartic sign','L*E/(12*k**3)','-L*E/(12*k**3)'),
    ('omitted drift motion','-J(move)','-J(0)'),
    ('omitted gain','D-gain(u-1)','D'),
    ('half rate','L=J(I(a.l,b.h),1)','L=J(I(a.l,b.h),J(1).a/2)'),
    ('missing amplitude slope','tau=alpha*shift**2-','tau=0-'),
    ('left mixed discount','sig**j/r;lt','sig**j;lt')]:
    need(s.count(f)==1)
    try:module(s.replace(f,g))
    except ArithmeticError:print('PASS rejected',case)
    else:raise ValueError(case)
v=json.loads((here/'proposals93.json').read_text(encoding='utf8'))[0]
L=read(v['lambda']).pad(10**23)
for key,i,err in [('p1',5,10**80),('ref',8,10**77),('f2',-1,10**83)]:
    alt=deepcopy(v)
    alt[key][i]+=err
    try:
        prices=at(alt,L)
        need(winner(gap(prices,'p'))==winner(gap(prices,'f'))==1)
    except ArithmeticError:print('PASS rejected damaged',key)
    else:raise ValueError(key)
