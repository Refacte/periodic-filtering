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
dat=f.chartlib.chart(i,3540,f.chartlib.model())
flow,data=f.setup(i,dat)
start=flow.__globals__['start']
y,T=data[3]
path,_,_=flow(i,data,y,T,None,144)
y,T=f.pairmid((y,T))
for d in (195,349,640,1176,1176):
    y,T=f.sweep(i,start,data,y,T,path,d)
row=[i,*y.real.man_exp(),*y.imag.man_exp()]
index,a,ea,b,eb=map(int,list(csv.reader(Path('positions124.csv').read_text().splitlines()))[i+1])
ctx.dps=1300
assert index==i and y.real==B(a)*B(2)**ea and y.imag==B(b)*B(2)**eb
print('position matches',i,*row[1:])
# Recompute at a new exact dyadic and enclose it independently of the old proof.
from inspect import getsource
import station121
y2,T2=f.sweep(i,start,data,y,T,path,1246)
ctx.dps=1300
assert y2.is_exact() and abs(y2-y)<B('1e-1165')
print('position refined',i,*y2.real.man_exp(),*y2.imag.man_exp(),flush=True)
st=getsource(station121.start)
for old,new in [('L,d,w=settings(j)',"L,d,w=2001,0,'.00724'"),
               ('if j==224','if j!=0'),('1e-903','1e-1240'),
               ('2e-903','2e-1240'),('1e-880','1e-1232')]:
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
f.sweep(i,strict,data,y2,T2,path,1290,True)
assert len(measure)==21000
ctx.dps=1290
for title,vs in [('incoming',measure[:-1]),('fold',measure[-1:])]:
    u=max((v.upper() for v in vs))
    print(title,'upper bound',u.str(15))
    assert u<B('1e-1232')
print('PASS validated node',i)
