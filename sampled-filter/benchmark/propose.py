"""Floating design proposals. Only verify.py makes numerical claims."""
import json, math, os, platform, sys, time
from pathlib import Path
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import numpy as np
import scipy
from numpy.polynomial import Polynomial as Poly
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from cases import *

def ramp(x,h,base,k,seven=False):
    if x<base-1e-6: return Poly([0])
    if x>=base+k-1e-6: return Poly([1])
    t=Poly([(x-base)/k,h/k])
    if seven:return t**4*(35+t*(-84+t*(70-20*t)))
    return t**3*(10+t*(-15+6*t))

def series(x,h,rates,mode,k):
    # Local coordinate is t in [0,1]. Truncating exp here only affects the proposal.
    l=np.array(rates,dtype=float)[:,None,None]
    r=np.arange(24)[None,None,:]
    e=np.exp(-l*x[None,:,None])
    p=(l*e*(-l*h[None,:,None])**r/np.array([math.factorial(int(i)) for i in range(24)],float)).mean(axis=0)
    if mode=='plain':return p
    q=np.zeros((len(x),31))
    for j,(t,s) in enumerate(zip(x,h)):
        a=ramp(t,s,4*k,k,mode=="seven")
        curve=1-a if mode in ('recent','seven') else a-ramp(t,s,4*k+1,k)
        y=np.convolve(curve.coef,p[j])
        q[j,:len(y)]=y
    return q

def solve(a,D,rates,start,end,mode='plain',k=0,ref=False,rounds=5):
    if len(a)==1: rounds=7
    x=np.array([j+float(p) for j in range(start,end) for p in a]+[float(end)])
    h=np.diff(x); x=x[:-1]; m=len(x);n=m+1
    p=series(x,h,rates,mode,k)
    v=np.arange(p.shape[1])[None,:]
    W=h*np.sum(p/(v+1),axis=1)
    U=h**2*np.sum(p/(v+2),axis=1)
    B=h**3*np.sum(p/(2*(v+3)),axis=1)
    factor=1/max(W)
    q=np.column_stack([B,-U*h,W*h*h/2,-h[:,None]**3*p/((v+1)*(v+2)*(v+3))])
    # q represents A(t)=h^3/2 integral_t^1 (s-t)^2 p(x+hs) ds
    z=np.arange(m); r=2*z
    idx0=np.concatenate([r,r,r,r+1,r+1]); col0=np.concatenate([z+1,z,n+z,n+z+1,n+z])
    u=np.ones(m)
    mat0=np.concatenate([u,-u,-h,u,-u])
    zs=[(-float(D),0)]*n; vs=[(None,None)]*n
    if ref: zs[-1]=vs[-1]=(0,0)
    t=np.tile(np.arange(8)/8,m); i=np.repeat(z,8)
    for level in range(rounds):
        right=np.where(i==np.roll(i,-1),np.roll(t,-1),1.)
        right[-1]=1.
        width=right-t
        count=len(i); cv=np.arange(count)+2*n
        y=np.concatenate([idx0,2*i,2*i+1])
        j=np.concatenate([col0,cv,cv])
        val=np.concatenate([mat0,-width*h[i]**2*(1-(right+t)/2),-width*h[i]])
        f=np.zeros(count)
        for c in q.T[::-1]: f=f*t+c[i]
        area=f-np.where(right==1.,0.,np.roll(f,-1))
        cost=np.r_[W,0.,U,0.,area]*factor
        mat=coo_matrix((val,(y,j)),shape=(2*m,len(cost))).tocsc()
        ans=linprog(-cost,A_eq=mat,b_eq=np.zeros(2*m),bounds=zs+vs+[(-1,1)]*count,method='highs-ds',
                    options={'dual_feasibility_tolerance':1e-10,'primal_feasibility_tolerance':1e-10,
                             'simplex_dual_edge_weight_strategy':'steepest-devex'})
        if not ans.success: raise ArithmeticError(ans.message)
        Q=np.r_[0.,-ans.eqlin.marginals[1:-1:2]/factor,0.]
        if level==rounds-1: break
        s=ans.x[2*n:]
        active=(np.abs(s)<.9999999)
        active |= ((t==0)&(s*Q[i]<0)) | ((right==1)&(s*Q[i+1]<0))
        flip=np.where((i[1:]==i[:-1]) & (np.abs(s[1:]-s[:-1])>1e-7))[0]
        active[flip]=active[flip+1]=True
        # Keep only materially resolved panels, avoid refining numerical noise deep in the tail.
        active &= width*W[i]*factor>2e-9
        if not np.any(active): break
        ii=i[active]
        tt=t[active]
        i=np.r_[i,ii,ii,ii]
        t=np.r_[t,tt+width[active]*.25,tt+width[active]*.5,tt+width[active]*.75]
        perm=np.lexsort((t,i));i=i[perm];t=t[perm]
    out={'Q':list(Q)}
    if ref: out.update(z=ans.x[:n].tolist(),v=ans.x[n:2*n].tolist())
    return out

def propose(name):
    a,rates,D=settings(name)
    out={'name':name}
    ts={}
    init=time.perf_counter()
    out['ref']=solve(a,D,rates,0,(REF*2 if min(rates)<F(1,8) else REF),ref=True,rounds=6)
    ts['ref']=time.perf_counter()-init
    for B in budgets(a):
        k=B//8
        init=time.perf_counter()
        out['D'+str(B)]=[solve(a,D,rates,0,B)]+[solve(a,D,[r],0,B) for r in rates]
        ts['D'+str(B)]=time.perf_counter()-init
        init=time.perf_counter()
        out['O'+str(B)]=[solve(a,D,rates,0,5*k,'recent',k)]+[solve(a,D,[r],4*k,5*k+1,'tail',k) for r in rates]
        ts['O'+str(B)]=time.perf_counter()-init
        if len(a)==1:
            init=time.perf_counter()
            out['S'+str(B)]=solve(a,D,rates,0,5*k,'seven',k)
            ts['S'+str(B)]=time.perf_counter()-init
    return out,ts

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    if len(sys.argv)<2:raise SystemExit('Usage: python -B propose.py NEW_DIRECTORY [case ...]')
    dest=Path(sys.argv[1])
    dest.mkdir(exist_ok=False)
    timing={}
    for name in sys.argv[2:] or CASES:
        record,times=propose(name)
        (dest/(name+'.json')).write_text(json.dumps(record,allow_nan=False,separators=(',',':'))+'\n',encoding='ascii')
        print(name, {k:round(t,3) for k,t in times.items()},flush=True)
        timing[name]=times
    (dest/'timing.json').write_text(json.dumps({'seconds':timing, 'python':platform.python_version(),
      'numpy':np.__version__,'scipy':scipy.__version__,'platform':platform.system()+' '+platform.machine()},indent=2)+'\n',encoding='ascii')

