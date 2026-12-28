"""Pointwise, fully coupled stationary solve. Proposals never certify themselves."""
from chart121 import seed,unpack,settings,B,C,ctx,Path,json,sys
from prefix114 import mm,mv,inv,delayed,final,poly
import prefix114
from fold105 import calc
from transpose118 import inp
from chain117 import unpack as un
prefix114.calc=calc
if not __debug__:raise ValueError
J,M=2450,21000
def vn(p):return max(abs(q).upper() for q in p)
def diff(u,v):return vn(x-y for x,y in zip(u,v))
def pairmid(u):return tuple(x.mid() for x in u)
def coeffs():
    buf=json.loads(inp('jets118.gz','c4a5196e906b9ebd5fd57b3ad38a4d45288c73ad38516c6f20e2d533d7564dbb',True))
    assert [v[0] for v in buf]==list(range(J,-1,-1))
    ctx.prec=340
    def read(v):
        assert len(v)==63
        return [B(c).mid()*2**(18*i) for i,c in enumerate(v)]
    return [(read(r[1]),read(r[2])) for r in reversed(buf)]
def at(r,z):
    a=r[-1]
    for u in reversed(r[:-1]):a=a*z+u
    return a
def init(j,enc):
    buf=coeffs()
    params,A,T=unpack(j,enc)
    z,a,sig,h=params
    assert abs(h)<B('.000151') and abs(h.imag)*21032< B('1.22') and abs(h.real)*21032<B('3.16')
    assert sum(abs(x)*B(2)**(-12*i) for i,x in enumerate(buf[0][0]))<2
    trial=tuple(at(r,z) for r in buf[0])
    ctx.prec=240
    refs=[tuple(at(r,z) for r in p) for p in buf]
    assert max(x.rad().upper() for p in refs for x in p)<B('1e-62')
    data,rows=un(inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'))
    ell=data[4][0]
    lin=ell/data[0][0].tanh(),ell
    assert vn(lin)<B('2.2')
    return params,A,T,trial,refs,lin
def start(j,y,params,A,T,proof):
    z,a,sig,h=params
    L,d,w=settings(j)
    W=B(w)
    v=B(M)
    for _ in range(12):
        U=((h*v).exp()-1)/h
        f=v-M-y-sig*(U.log()-h*v)
        v=(v-f/(1-sig/U)).mid()
    if proof:
        U=((h*v).exp()-1)/h
        assert abs(v-M)<30 and abs(v-M-y-sig*(U.log()-h*v))<B('1e-903')
        dz=B(0,'2e-903')
        v+=C(dz,dz) if j==224 else dz
    U=((h*v).exp()-1)/h
    s=U.rsqrt()
    assert abs(s)<W
    ds=-s*(1+h*U)/(2*(U-sig))
    def val(row):
        v,t=row[-1],0
        x=s/W
        for a0 in reversed(row[:-1]):
            t=t*x+v
            v=v*x+a0
        return v,t*ds/W
    p,q=val(A),val(T)
    state=p[0],q[0]
    if proof:
        om=B('.131')*(W/B('.026'))**(L+1) if L<2001 else B(0)
        assert diff(state,pairmid(state))+om<B('1e-880'),(s.str(7),om.str(7))
    return pairmid(state),pairmid((p[1],q[1]))
def guard(i,x,h,lin):
    ctx.prec=145
    S=(-1)**i*(((h*i).exp()-1)/h).rsqrt()
    assert vn(x)<B('.054') and diff(x,[u*S for u in lin])<B('.009'),(i,x[0].str(6))
def flow(j,data,y,T0,prev,dps,proof=False,trial=False):
    par,A,T,_,refs,lin=data
    z,a,sig,h=par
    ctx.dps=dps
    c=1-2/(1+(2*a).exp());R=(-4*a).exp()
    x,dx=start(j,y,par,A,T,proof)
    stack=[None]*(M+1)
    stack[M]=x
    if proof:guard(M,x,h,lin)
    bound=B(0)
    for i in range(M-1,0,-1):
        ctx.dps=dps
        (G,F),H=delayed(x,a,c,R)
        if prev is None:
            t=-x[1] if i>J else refs[i][1].mid()
            iters=(32,54,91,dps,dps,dps) if i>J else (dps,dps,dps)
        else:
            t=prev[i][1]
            iters=(dps,dps)
        for prec in iters:
            ctx.dps=prec
            v=2+c-t
            w=(2+c-G)/v
            g,u,b,_,_=calc(w,t,a,c,-2)
            t=(t-(g-F)/(b+u*w/v)).mid()
        d=((2+c-G)/(2+c-t)-1).mid()
        w=1+d
        g,u,b,_,_=calc(w,t,a,c,-2)
        x=d,t
        stack[i]=x
        if proof:
            assert d.is_exact() and t.is_exact()
            r=vn(((2+c)*d-w*t+G,g-F))
            assert r<B('1e-877'),(i,r.str(6))
            bound=max(bound,r)
            if i>=J:guard(i,x,h,lin)
            if i<=J:assert diff(x,refs[i])<B('2e-37'),(i,diff(x,refs[i]).str(6))
        else:
            r,s=mv(H,dx)
            dx=pairmid(mv(inv((2+c-t,-w,u,b)),(-r,s)))
    ctx.dps=dps
    (G,F),H=delayed(x,a,c,R)
    f,(g1,g2,t1,t2)=final(G,F,T0,a,c)
    if proof:
        assert y.is_exact() and T0.is_exact() and diff((y,T0),refs[0])<B('2e-37')
        assert vn(f)<B('1e-862'),vn(f).str(6)
        print('all rows',bound.str(6),'fold',vn(f).str(6),flush=True)
        return stack
    gy,fy=mv(H,dx)
    e,k=mv(inv((g1*gy-fy,t1,g2*gy,t2)),f)
    print('proposal',dps,'fold',vn(f).str(6),'step',vn((e,k)).str(6),flush=True)
    return stack,(y-e).mid(),(T0-k).mid()
def solve(j,enc):
    data=init(j,enc)
    y,T=data[3]
    stack=None
    for n in (143,236,407,728,923,923):
        stack,y,T=flow(j,data,y,T,stack,n)
    stack=flow(j,data,y,T,stack,923,proof=True)
    dy=y-data[3][0]
    assert B('1e-150')<abs(dy)<B('1e-50')
    print('PASS node',j,'nonzero position correction',dy.str(13))
    print('stationary 2450',*(x.str(31) for x in stack[J]))
    for name,x in zip(('Y','T0','A2450','T2450'),(y,T,*stack[J])):
        for label,b in zip(('real','imag'),(x.real,x.imag)):
            if label=='imag' and j!=224:continue
            # Include the stationary inverse charge, including coordinate change.
            text=(b+B(0,'1e-839')).str(845,more=True)
            assert B(text).contains(b+B(0,'1e-840')) and B(text).rad()<B('1e-838')
            print('endpoint',name,label,text)
if __name__=='__main__':
    for n in (list(map(int,sys.argv[1:])) or [0,224,1792]):solve(n,seed(n))
