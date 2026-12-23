'''Untrusted numerical proposal generator. Run in a scratch directory.
Only compressed85.py checks costs, feasibility and brackets.'''
from compressed85 import *
from overlap82 import Tapered,propose
from dense80 import Problem
from pathlib import Path
import json

def terminal(bank,m,J):
    bank=read_bank(bank)
    return velocity(bank,m,(m+1)//4)*(1-F(4,J*J))

def prefix(bank,D,k):
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.optimize import linprog
    J=2*k*k;m=4*k-1;n=m+1
    target=terminal(bank,m,J)
    o=Problem((F(0),),D,J,bank,m,120)
    grid=[F(i,J) for i in range(J+1)]
    # Split each first-period panel by a monotone G upper bound.
    L=max(c*l*min(F(1,4),1/l)**3/18 for c,l in bank)
    budget=(o.area(0,F(0),F(1)).l+L/2)/(J*J)
    first=[F(0)]
    for l in grid[:-1]:
        count=max(1,ceil(o.G(0,l).r/(J*budget)))
        check(count<10**6)
        first.extend(l+F(t,J*count) for t in range(1,count+1))
    I=[];C=[];V=[];cost=[0.]*(2*n)
    def put(i,j,x):
        I.append(i);C.append(j);V.append(float(x))
    # Use per-pole relative first moments and reusable area tables.
    @lru_cache(None)
    def area(l,a,b):
        e=lambda t:mid(swift(box(l*t),o.k))
        return ((e(a)-e(b))/l**2-(b-a)*e(1)*(1/l+1-(a+b)/2))
    for j in range(m):
        W,U=o.data[j]
        cost[j]=float(mid(W));cost[n+j]=float(mid(U))
        put(2*j,j+1,1);put(2*j,j,-1);put(2*j,n+j,-1)
        put(2*j+1,n+j+1,1);put(2*j+1,n+j,-1)
        g=first if j==0 else grid
        weights=[(c*mid(swift(box(l*j),o.k)),l) for c,l in bank]
        for a,b in zip(g,g[1:]):
            i=len(cost)
            put(2*j,i,-(b-a)*(1-(a+b)/2));put(2*j+1,i,a-b)
            cost.append(float(sum(w*area(l,a,b) for w,l in weights)))
    mat=coo_matrix((V,(I,C)),shape=(2*m,len(cost))).tocsr()
    bounds=[(-float(o.D),0)]*m+[(0,0)]+[(None,None)]*m+[(float(target),)*2]+[(-1,1)]*(len(cost)-2*n)
    v=np.array(cost)
    sol=linprog(-v/max(v),A_eq=mat,b_eq=np.zeros(2*m),bounds=bounds,
        method='highs',options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
    if not sol.success:raise ArithmeticError(sol.message)
    z=[min(F(0),max(-o.D,F(float(x)))) for x in sol.x[:n]]
    u=[F(float(x)) for x in sol.x[n:2*n]]
    z[-1]=F(0);u[-1]=target
    # Retract toward zero heights and zero interior speeds, holding the
    # requested terminal speed fixed. Reference last-cell slack >=47/64.
    bad=max([F(0)]+[(u[j+1]-u[j])**2+4*abs(z[j+1]-z[j]-(u[j]+u[j+1])/2)-1 for j in range(m)])
    factor=F(47,64)/(bad+F(47,64))
    st=[[factor*z[j],factor*u[j]] for j in range(m)]+[[0,target]]
    for x,y in zip(st,st[1:]):profile(F(1),*x,*y)
    prices=[F(0)]+[-F(float(y))*F(float(max(v))) for y in sol.eqlin.marginals[1::2]]
    return st,dict(prices=prices,J=J,first=len(first)-1,variables=len(cost),shrink=str(1-factor))

def make(k,D,bank,P=None):
    D=parse(D);bank=read_bank(bank)
    states,meta=prefix(bank,D,k)
    # Local height proposals have separate resolution parameter P.
    if P is None:P=max(48,8*k)
    grid=[F(i,P) for i in range(P+1)]
    out=[]
    guard=190+bits((k+1)**8*(1+sum(1/l**12 for c,l in bank)))
    for i,b in enumerate([bank]+[((F(1),l),) for c,l in bank]):
        # Resolve the initial exponential even in a very fast tail.
        # An unresolved negligible component can instead use zero heights.
        extra=ceil(6*k*b[0][1]) if i else 0
        if extra>4096:
            out.append([0]*(k+2))
            continue
        o=Tapered((F(0),),D,b,k,i>0,guard+extra)
        prop=propose(o,[grid]*o.m)
        out.append(list(prop.q))
    return dict(k=k,D=D,bank=bank,states=states,heights=out,LP=meta,panels=P)

cases={'mild':(4,'1/64',[('1/3','1/1000'),('2/3',1)]),
       'wide':(4,1,[('1/2','1e-6'),('1/2',1)]),
       'three':(4,'1/8',[('1/4','1e-12'),('1/2','1e-6'),('1/4',1)]),
       'deep':(4,'1/16',[('1/4','1e-20'),('1/4','1e-8'),('1/4','1e-3'),('1/4',1)]),
       'near':(4,'1/4',[('1/3','1e-6'),('1/3','1000001/1000000000000'),('1/3','1/32')]),
       'stiff':(4,'1/2',[('1/4','1/500'),('3/4',16)]),
       'mild8':(8,'1/64',[('1/3','1/1000'),('2/3',1)])}
if __name__=='__main__':
    import sys,time
    path=Path('cases85');path.mkdir(exist_ok=True)
    for name in sys.argv[1:] or cases:
        t=time.perf_counter()
        z=make(*cases[name])
        (path/(name+'.json')).write_text(json.dumps(z,default=str,indent=1)+'\n',encoding='utf8',newline='\n')
        print(name,z['LP']['variables'],float(parse(z['LP']['shrink'])),round(time.perf_counter()-t,2),flush=True)
