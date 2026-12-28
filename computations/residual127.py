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
# Observe exactly those quantities tested against tolerances in the old writer.
norm=f.vn
measure=[]
def collect(z):
    v=norm(z)
    measure.append(v)
    return v
f.vn=collect
f.sweep(i,start,data,y,T,path,1180,True)
assert len(measure)==21000
ctx.dps=1180
for title,vs in [('incoming',measure[:-1]),('fold',measure[-1:])]:
    u=max((v.upper() for v in vs))
    print(title,'upper bound',u.str(15))
    assert u<B('1e-1140')
print('PASS stricter final residual at node',i)
