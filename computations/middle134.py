"""Full degree-2351 scalar worker for the order-361 solve. See Solver134.md.
A node is not a coefficient. Use only with the matching verified complete ledger.
"""
from pathlib import Path as P
import inspect,sys,hashlib
from flint import arb as B, acb as C, arb_series,arb_poly,ctx
import nodes120 as base,branch120 as br,fast122 as f,station121 as st
assert __debug__
N,L,M,J=489,2351,21000,2450
W='.00724'
def sub(fn,replacements,extra=None):
    s=inspect.getsource(fn)
    for a,b in replacements:
        assert s.count(a)==1,a
        s=s.replace(a,b)
    ns=dict(fn.__globals__)
    if extra:ns.update(extra)
    exec(compile(s,fn.__name__+'134','exec'),ns)
    return ns[fn.__name__]

def parameters(i,n=N,digits=4740):
    assert 0<=2*i<=n
    model=br.model()
    ctx.dps=digits+55
    z=br.node(i,n,B('59e-7'))
    a,b,h=br.solve(z,model,digits)
    sig=(2*b-1)/h
    assert abs(sig)<2 and abs(a-B('.9575'))<B('.001')
    if 2*i in (0,n):
        assert all(t.imag.contains(0) for t in (z,a,b,h,sig))
        z,a,b,h,sig=(t.real for t in (z,a,b,h,sig))
    return (z,a,sig,h),b

def chart(i):
    par,b=parameters(i)
    z,a,sig,h=par
    ns={}
    if 2*i in (0,N):z,a,b,h=map(C,(z,a,b,h))
    raw=sub(base.raw,[],ns)
    from triangle122 import compose
    print('inputs',i,N,L,M,ctx.dps,flush=True)
    v=raw(z,a,L)
    print('raw',i,len(v[0]),len(v[1]),flush=True)
    ctx.dps=3720
    y=compose(b,h,v,B(W))
    assert all(len(row)==L+1 for row in y)
    if 2*i in (0,N):
        assert all(t.imag.contains(0) for row in y for t in row)
        y=[[t.real for t in row] for row in y]
    width=sum(t.rad() for row in y for t in row)
    print('composed',i,width.str(8),flush=True)
    assert width<B('1e-1640') and sum(t.rad() for t in par)<B('1e-1640')
    assert sum(abs(t) for row in y for t in row)<B('.19')
    return (par,*y)

def solve(i,dat):
    real=2*i in (0,N)
    j=0 if real else i
    init=sub(st.init,[('params,A,T=unpack(j,enc)','ctx.dps=1685;params,A,T=enc')])
    start=sub(st.start,[('L,d,w=settings(j)',"L,d,w=2351,0,'.00724'"),('if j==224','if j!=0'),
        ('1e-903','1e-1640'),('2e-903','2e-1640'),('1e-880','1e-1610'),
        ('        assert diff(state,pairmid(state))+om',"""        print('terminal',(diff(state,pairmid(state))+om).upper().str(18),flush=True)
        assert diff(state,pairmid(state))+om""")])
    flow=sub(st.flow,[],{'start':start})
    data=init(j,dat)
    y,T=data[3]
    path,_,_=flow(j,data,y,T,None,144)
    y,T=st.pairmid((y,T))
    for d in (195,349,640,1150,1625):
        y,T=f.sweep(j,start,data,y,T,path,d)
    ctx.dps=1685
    assert y.is_exact() and T.is_exact()
    print('position',i,*y.real.man_exp(),*y.imag.man_exp(),flush=True)
    costs=[]
    def measure(z):
        x=st.vn(z)
        costs.append(x)
        return x
    check=sub(f.sweep,[('1e-1130','1e-1600'),('1e-1120','1e-1600')],{'vn':measure})
    check(j,start,data,y,T,path,1685,True)
    assert len(costs)==M
    print('ordinary',max(t.upper() for t in costs[:-1]).str(18))
    print('fold',costs[-1].upper().str(18))
    print('PASS complete stationary path',i,N,L,M,flush=True)
if __name__=='__main__':
    i=int(sys.argv[1])
    solve(i,chart(i))

