"""Untrusted numerical proposals. Use locate.verify to validate every result."""
import math
import numpy as np
from scipy.optimize import least_squares,brentq
from locate import parse,screen,verify,locate
from itertools import combinations

def propose(poles,n,active,offset=1e-7,tail='slow'):
    rows=[(float(r),sum(math.ldexp(float(b),k) for b,k in items)) for r,items in parse(poles)]
    M=[0.];m=[];p=[];K=[]
    for j in range(n+1):
        cur=[(t,a*math.exp(-t*j)) for t,a in rows if t*j<710]
        p.append(sum(a for _,a in cur))
        m.append(sum(a*(1-math.exp(-t)*(1+t))/t**2 if t>.001 else
                     a*(.5+t*(-1/3+t*(1/8+t*(-1/30+t/144)))) for t,a in cur))
        if j:M.append(m[j-1]+sum(a*(t+math.expm1(-t))/t**2 if t>.001 else
                    a*(.5+t*(-1/6+t*(1/24+t*(-1/120+t/720)))) for t,a in cur))
        K.append([(t,a/t**2,math.expm1(-t)) for t,a in cur])
    free=[i for i in range(n+1) if i not in active]
    u=free[1:-1]
    def calc(y,term,deriv=False):
        x=np.zeros(n+1);x[n]=term
        x[u]=[v*m[i] for i,v in zip(u,y)]
        for i in active:x[i]=(x[i-1]+x[i+1]-M[i])/2
        f=np.zeros(n+1)
        jac=np.zeros((n+1,n+1))
        for i in range(n):
            X,Y=x[i:i+2]
            def val(v):
                return X*(1-v)+Y*v+sum(b*((math.expm1(-t*v)-v*q) if t>.01 else t*t*v*((v-1)/2-t*(v**2-1)/6+t*t*(v**3-1)/24-t**3*(v**4-1)/120+t**4*(v**5-1)/720)) for t,b,q in K[i])
            def slope(v):
                return Y-X+sum(b*((-t*math.exp(-t*v)-q) if t>.01 else t*t*(v-.5-t*(3*v**2-1)/6+t*t*(4*v**3-1)/24-t**3*(5*v**4-1)/120+t**4*(6*v**5-1)/720)) for t,b,q in K[i])
            c=.5
            if val(c)>=0:
                if slope(0)<0<slope(1):c=brentq(slope,0.,1.)
                else:c=0. if X<Y else 1.
            if val(c)>=0:
                f[i]+=.5;f[i+1]+=.5
                continue
            a=brentq(val,0,c) if X>0 else 0.
            v=brentq(val,c,1.) if Y>0 else 1.
            b=1-v
            f[i]+=a*(2-a)+b*b-.5;f[i+1]+=b*(2-b)+a*a-.5
            for z in (a,v):
                if 0<z<1:
                    w=np.array([1-z,z])
                    jac[i:i+2,i:i+2]+=np.outer(w,w)*(2/abs(slope(z)))
        for j in active:
            for i in (j-1,j+1):
                f[i]+=f[j]/2
                jac[i]+=jac[j]/2
        for j in active:
            for i in (j-1,j+1):jac[:,i]+=jac[:,j]/2
        return f[u],jac[np.ix_(u,u)]*np.array([m[i] for i in u])
    y0=np.array([.19 for i in u])
    for i in active:
        a=u.index(i-1);b=u.index(i+1)
        y0[b]=.236
        y0[a]=(M[i]-.236*m[i+1]-.012*m[i])/m[i-1]
    def solve(t,y,err):
        e=least_squares(lambda z:calc(z,t)[0]-err,y,jac=lambda z:calc(z,t)[1],xtol=1e-13,gtol=1e-13,ftol=1e-13,max_nfev=140)
        return e.x
    y0=solve(.09375*p[n],y0,0.)
    ends=[0.,.16*p[n]] if tail=='slow' else [-m[n-1],2*m[n]]
    extreme=[]
    for k,t in enumerate(ends):
        err=np.array([offset*(-1)**(l+len(u)+k+1) for l in range(len(u))])
        z=solve(t,y0,err)
        extreme.append(z)
    return dict(n=n,tail=tail,active=list(active),
                bounds={str(j):[repr(float(z*m[j])) for z in sorted(a)] for j,a in zip(u,zip(*extreme))})

def find(poles,n=24,offset=1e-8,budget=16,verbose=False):
    cand=screen(poles)['candidates']
    if not cand:return None
    if max(cand)+2>n:raise ValueError('increase cut')
    count=0
    for size in range(min(len(cand),2*(len(poles)-1)),-1,-1):
        for active in combinations(cand,size):
            if any(j+1 in active for j in active):continue
            for tail in ['slow','general']:
                count+=1
                if count>budget:raise ValueError('proposal budget')
                try:
                    q=propose(poles,n,active,offset,tail)
                    d=verify(poles,q)
                    return q
                except (ValueError,OverflowError,ZeroDivisionError) as e:
                    if verbose:print(active,tail,str(e)[:140])
    raise ValueError('no validated box')

if __name__=='__main__':
    for l,a,s in [(12,4000000,'.001'),(13,6000000,'.001'),(14,12000000,'.001'),
                  (25,2500000000,'1e-8'),(30,30000000000,'1e-9'),(40,10**12,'.001'),
                  (10,100000,'0.0001'),(9,300000,'0.001')]:
        p=[(l,a),(s,1)]
        print(l,screen(p))
        try:print(l,locate(p,0,find(p,verbose=True)))
        except ValueError as e:print(str(e))
