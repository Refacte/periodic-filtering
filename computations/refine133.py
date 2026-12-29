"""Repeat one 21000-site proposal and retain its exact position and observed residuals.
This is an optional expensive run, distinct from the transcript suite.
"""
import sys, csv
from pathlib import Path
import fast122 as f
from fast122 import B,ctx
if not __debug__:raise RuntimeError
i=int(sys.argv[1])
assert 0<=i<215
from inspect import getsource
def chart133(i):
    src=getsource(f.chartlib.chart)
    assert src.count('ctx.dps=2710')==1
    ns=dict(vars(f.chartlib))
    exec(compile(src.replace('ctx.dps=2710','ctx.dps=3070'),'chart133','exec'),ns)
    return ns['chart'](i,3920,f.chartlib.model())
# Same angular grid. A smaller sampling radius suppresses aliasing.
from branch120 import node
f.chartlib.mesh=lambda j:node(j,429,B('5900000e-12'))
dat=chart133(i)
flow,data=f.setup(i,dat)
start=flow.__globals__['start']
y,T=data[3]
path,_,_=flow(i,data,y,T,None,144)
y,T=f.pairmid((y,T))
for d in (195,349,640,1150,1435):
    y,T=f.sweep(i,start,data,y,T,path,d)
ctx.dps=1490
y2,T2=y,T
assert y2.is_exact()
print('position refined',i,*y2.real.man_exp(),*y2.imag.man_exp(),flush=True)
import station121
st=getsource(station121.start)
for old,new in [('L,d,w=settings(j)',"L,d,w=2001,0,'.00724'"),
               ('if j==224','if j!=0'),('1e-903','1e-1430'),
               ('2e-903','2e-1430'),('1e-880','1e-1390')]:
    assert st.count(old)==1
    st=st.replace(old,new)
assert st.count("        assert diff(state,pairmid(state))+om")==1
st=st.replace("        assert diff(state,pairmid(state))+om", """        print('terminal upper bound',(diff(state,pairmid(state))+om).upper().str(18),flush=True)
        assert diff(state,pairmid(state))+om""")
ns=dict(vars(station121))
exec(compile(st,'strict_terminal.py','exec'),ns)
strict=ns['start']
norm=f.vn
measure=[]
def collect(z):
    v=norm(z)
    measure.append(v)
    return v
f.vn=collect
f.sweep(i,strict,data,y2,T2,path,1490,True)
assert len(measure)==21000
ctx.dps=1490
for title,vs in [('incoming',measure[:-1]),('fold',measure[-1:])]:
    u=max((v.upper() for v in vs))
    print(title,'upper bound',u.str(15))
    assert u<B('1e-1390')
print('PASS validated node',i)
