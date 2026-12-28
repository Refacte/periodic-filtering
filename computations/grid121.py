"""429-node stationary contour. Run one independent node per command, sequentially or in separate directories.
The default runs the real node. Other indices 1..214 are independent. See StationReview121.md.
"""
from pathlib import Path
import sys,hashlib
import station121 as st
from chart121 import solve,model,node,settings,raw,compose,B,C,ctx
if not __debug__:raise ValueError("enable assertions")
N=429
def mesh(i):
    assert 0<=i<215
    return node(i,N,B('6381510e-12'))
def trial(i,d):
    m=model()
    ctx.dps=d+40
    z=mesh(i)
    a,b,h=solve(z,m,d)
    sig=(2*b-1)/h
    assert abs(sig)<2 and abs(a-B('.9575'))<B('.001')
    v=compose(z,b,h,raw(z,a,2001),B('.00724'))
    width=sum(t.rad() for row in v for t in row)
    assert width<B('1e-1190'),width.str(8)
    ans=[[z,a,sig,h],*v]
    assert all(sum(t.rad() for t in row)<B('1e-1190') for row in ans)
    if i==0:
        assert all(t.imag.contains(0) for row in ans for t in row)
        ans=[[t.real for t in row] for row in ans]
    print('verified chart',i,'width',width.str(7),flush=True)
    return ans
def setup(i,dat):
    # Reuse the path proof with one choice of tolerances and an untruncated chart.
    src=Path('station121.py').read_text()
    src=src[src.index('def init('):src.index('def solve(')]
    for k,v in [('params,A,T=unpack(j,enc)','ctx.dps=1200\n    params,A,T=enc'),
                ('L,d,w=settings(j)',"L,d,w=2001,0,'.00724'"),
                ('if j==224','if j!=0'),('1e-903','1e-1160'),('2e-903','2e-1160'),
                ('1e-880','1e-1150'),('1e-877','1e-1130'),('1e-862','1e-1120')]:
        assert src.count(k)==1,k
        src=src.replace(k,v)
    ns=dict(vars(st))
    exec(compile(src,'precision_adjusted_path.py','exec'),ns)
    return ns['flow'],ns['init'](i,dat)
def run(i,d):
    flow,data=setup(i,trial(i,d))
    stack=None
    y,t=data[3]
    for n in (143,236,407,728,1178,1178):
        stack,y,t=flow(i,data,y,t,stack,n)
    flow(i,data,y,t,stack,1180,proof=True)
    # The path allowances give d_J <= 3 C 1e-1129, d_O <= 3000 1e-1130 and d_F <= 1e-1120.
    # The projected error is below 1e-1107, allowing serialization at 1100 places.
    z,a,sig,h=data[0]
    q=h*(y-data[3][0])/(2*z)
    print('PASS coupled grid',N,'node',i,'at 6381510e-12',flush=True)
    for key,b in (('real',q.real),('imag',q.imag)):
        s=(b+B(0,'1e-1106')).str(1114,more=True)
        assert B(s).contains(b+B(0,'1e-1107')) and B(s).rad()<B('1e-1105')
        print('sample',i,key,s)
if __name__=='__main__':
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    d=int(sys.argv[2]) if len(sys.argv)>2 else (3550 if i==0 else 4100)
    run(i,d)
