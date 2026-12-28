"""Single forward elimination of the correction at all sites. Proof by fresh residual.
Run in edition root. LOG FILES FROM THIS RUN MUST BE CHECKED BEFORE RECONSTRUCTION.
"""
import sys
from time import perf_counter
from station121 import J,M,guard,pairmid,vn,diff,calc,mv,inv,final,B,C,ctx
from grid121 import setup,N
import accelerate122 as chartlib
if not __debug__:raise RuntimeError("enable assertions")
def sweep(j,start,data,y,T0,path,dps,proof=False):
    par,A,T,_,refs,lin=data
    z,a,sig,h=par
    ctx.dps=dps
    c=1-2/(1+(2*a).exp())
    R=(-4*a).exp()
    top,slope=start(j,y,par,A,T,proof)
    if proof:
        # Directly use the recomputed terminal midpoint.
        path[M]=top
        tol=B('1e-1130')
    else:
        bias=pairmid((top[0]-path[M][0],top[1]-path[M][1]))
        corrections=[None]*(M+1)
        corrections[M]=bias,slope
    for i in range(M,0,-1):
        ctx.dps=dps
        d,t=path[i]
        w=1+d
        f,fw,ft,g,b=calc(w,t,a,c,-2)
        if i<M:
            r=(2+c)*d-w*t+G
            s=f-F
            if proof:
                assert vn((r,s))<tol,(i,vn((r,s)).str(7))
            else:
                a1,b1=mv(H,bias)
                a2,b2=mv(H,slope)
                V=inv((2+c-t,-w,fw,ft))
                bias=pairmid(mv(V,(-r-a1,-s+b1)))
                slope=pairmid(mv(V,(-a2,b2)))
                corrections[i]=bias,slope
        G=(2-c)*d+w*t
        F=R*(f+4*b)
        if proof:
            assert d.is_exact() and t.is_exact()
            if i>=J:guard(i,path[i],h,lin)
            if i<=J:assert diff(path[i],refs[i])<B('2e-37')
        else:
            H=(2-c+t,w,R*(fw+4*(a*g-b)/w),R*(ft+4*a*b))
    ctx.dps=dps
    f,(g1,g2,t1,t2)=final(G,F,T0,a,c)
    if proof:
        assert y.is_exact() and T0.is_exact() and diff((y,T0),refs[0])<B('2e-37')
        assert vn(f)<B('1e-1120'),vn(f).str(8)
        return
    dg,df=mv(H,bias)
    gy,fy=mv(H,slope)
    dy,dt=pairmid(mv(inv((g1*gy-fy,t1,g2*gy,t2)),(-f[0]-g1*dg+df,-f[1]-g2*dg)))
    for i in range(1,M+1):
        (e,k),(p,q)=corrections[i]
        u,v=path[i]
        path[i]=pairmid((u+e+p*dy,v+k+q*dy))
    return pairmid((y+dy,T0+dt))
def stationary(i,dat,detail=False):
    t0=perf_counter()
    flow,data=setup(i,dat)
    start=flow.__globals__['start']
    y,T=data[3]
    path,_,_=flow(i,data,y,T,None,144)
    y,T=pairmid((y,T))
    for d in (195,349,640,1176,1176):
        y,T=sweep(i,start,data,y,T,path,d)
        if detail:print('step',i,d,perf_counter()-t0,flush=True)
    sweep(i,start,data,y,T,path,1180,True)
    if detail:print('proof',i,perf_counter()-t0,flush=True)
    z,a,sig,h=data[0]
    q=h*(y-data[3][0])/(2*z)
    lines=[f'PASS coupled grid {N} node {i} at 6381510e-12']
    for key,b in (('real',q.real),('imag',q.imag)):
        s=(b+B(0,'1e-1106')).str(1114,more=True)
        assert B(s).contains(b+B(0,'1e-1107')) and B(s).rad()<B('1.02e-1106')
        lines.append(f'sample {i} {key} {s}')
    return '\n'.join(lines)+'\n'
def run(i,models,detail=False):
    return stationary(i,chartlib.chart(i,3540,models,detail),detail)
if __name__=='__main__':
    models=chartlib.model()
    i=int(sys.argv[1]) if len(sys.argv)>1 else 0
    print(run(i,models,'--time' in sys.argv),end='')
