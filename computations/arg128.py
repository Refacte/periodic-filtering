"""Repeat the parameter solve and the complete scalar preamble, without charts.
Run from the package root with the pinned interpreter, assertions required.
This calculation is conditional on deterministic scalar inputs and replay (see review).
"""
import flint,csv,sys,hashlib
from pathlib import Path
sys.path.insert(0,str(Path.cwd()))
from flint import arb as B, acb as C, ctx
from grid121 import solve,mesh,model
from station121 import M
if not __debug__:raise RuntimeError
assert flint.__version__=='0.9.0' and flint.__FLINT_VERSION__=='3.6.0'
assert hashlib.sha256(Path('positions124.csv').read_bytes()).hexdigest()=='4efe5e76e84709bc9b84e636bfa11264264fb8ca9408ad8c49eb717363e0de9c'
m=model()
# Use exactly the precision substitutions of grid121.setup on the scalar portion.
from inspect import getsource
import station121,grid121,accelerate122
st=getsource(station121.start)
grid=getsource(grid121.setup)
for old,new in [('L,d,w=settings(j)',"L,d,w=2001,0,'.00724'"),
                ('if j==224','if j!=0'),('1e-903','1e-1160'),('2e-903','2e-1160')]:
    assert st.count(old)==1 and old in grid and new in grid
    st=st.replace(old,new)
st=st[:st.index('    def val(')].replace('        dz=B','        v0=v\n        dz=B')+'    return s/W,v0\n'
ns=dict(vars(station121))
exec(compile(st,'terminal_scalar_preamble.py','exec'),ns)
preamble=ns['start']
src=getsource(accelerate122.chart)
assert 'ctx.dps=d+40' in src and 'a,b,h=solve(z,models,d)' in src
assert 'sig=(2*b-1)/h' in src
def calc(i,a,x,c,t):
    ctx.dps=3580
    z=mesh(i)
    aa,b,h=solve(z,m,3540)
    sig=(2*b-1)/h
    ctx.dps=2710
    if i==0:
        sig,h=sig.real,h.real
        y=B(a)*B(2)**x
        assert c==0
    else:
        y=C(B(a)*B(2)**x,B(c)*B(2)**t)
    assert y.is_exact()
    ctx.dps=1180
    assert ctx.prec==3923
    u,v=preamble(i,y,[z,aa,sig,h],None,None,True)
    ctx.dps=1450
    U=(h*v).expm1()/h
    res=abs(v-M-y-sig*(U.log()-h*v))
    assert res<B('4e-1177')
    E=res*2
    w=v+(C(B(0,E),B(0,E)) if i else B(0,E))
    T=(h*w).expm1()/h
    assert T.real>19000 and abs(sig/T)<B('.001')
    q=T.rsqrt()/B('.00724')
    assert abs(q)<B('.995') and abs(u.mid())<B('.995')
    assert abs(q-u.mid())<B('7e-1171') and u.rad()<B('8e-1164')
    return res,abs(q-u.mid()),u.rad()
rows=list(csv.reader(Path('positions124.csv').read_text().splitlines()))[1:]
assert len(rows)==215
errs=[]
for j,r in enumerate(rows):
    i,*data=map(int,r)
    assert i==j
    errs.append(calc(i,*data))
assert len(errs)==215
print('215 terminal scalar arguments')
print('root residual, argument midpoint discrepancy, argument radius',*[max(v).str(9) for v in zip(*errs)])
qmean=(errs[0][1]+2*sum(x[1] for x in errs[1:]))/429
print('mean discrepancy',qmean.str(9))
assert qmean<B('1.1e-1171')
ctx.dps=130
R=B('6381510e-12')
assert B('.131')/(1-R/B('.003'))<B('.14')
a=B('.00724')/B('.026')
assert a<B('.28') and 2*a<1
assert B('.14')*a<B('.04')
assert 2001*2*B('1e-1178')+B('2e-1190')<B('5e-1175')
assert 2**3922>10**1180
assert B('.04')*B('7e-1171')+B('5e-1175')<B('3e-1172')
assert B('.04')*qmean+B('5e-1175')<B('5e-1173')
print('PASS terminal input and conditional midpoint budgets')
