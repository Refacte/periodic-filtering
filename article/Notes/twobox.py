"""High-precision proposal for the two simultaneous lags. Only verify accepts it."""
from mpmath import mp
import json
from locate import verify,screen
P=[('0.001',2),(43,1,149)]
def two(n=51,offset='1e-24',digits=77):
    mp.dps=digits
    o=mp.mpf(0)
    lam=[mp.mpf('.001'),mp.mpf(43)]
    am=[mp.mpf(2),mp.mpf(2)**149]
    cur=[[(t,a*mp.exp(-t*j)/t**2,mp.expm1(-t)) for t,a in zip(lam,am) if t*j<4*digits] for j in range(n+1)]
    m=[sum(c*(1-(1+t)*(1+u)) for t,c,u in r) for r in cur]
    M=[o]+[m[i-1]+sum(c*(t+u) for t,c,u in cur[i]) for i in range(1,n+1)]
    h=[1,3]+list(range(5,n))
    pN=sum(t*t*c for t,c,u in cur[n])
    # reduced Hessian is tridiagonal
    def solve(y,term,err):
        for step in range(32):
            x=[o]*(n+1);x[n]=term
            for j in h:x[j]=y[j]
            for j in (2,4):x[j]=(x[j-1]+x[j+1]-M[j])/2
            f=[o]*(n+1);diag=[o]*(n+1);cross=[o]*(n+1)
            for i in range(n):
                
                l=i if i not in (2,4) else i-1
                a,b=x[i],x[i+1]
                def val(t):
                    e=[mp.exp(-u*t) for u,_,_ in cur[i]]
                    return (a*(1-t)+b*t+sum(c*(g-1-t*q) for g,(u,c,q) in zip(e,cur[i])),
                            b-a+sum(c*(-u*g-q) for g,(u,c,q) in zip(e,cur[i])))
                roots=[]
                for t,yes in [(o,a>0),(mp.mpf(1),b>0)]:
                    if not yes:continue
                    for _ in range(130):
                        value,sl=val(t);adj=value/sl;t-=adj
                        if abs(adj)<mp.mpf('1e-49'):break
                    else:raise ValueError(('root',step,i,mp.nstr(a,16),mp.nstr(b,16),mp.nstr(t,16),mp.nstr(adj,10)))
                    if not 0<t<1:raise ValueError(('missing',i,float(a),float(b),float(t)))
                    roots.append(t)
                    r=(t+i-l)/(2 if i in (1,2,3,4) else 1)
                    w=2/abs(sl)
                    diag[l]+=w*(1-r)**2
                    diag[l+(2 if i in (1,2,3,4) else 1)]+=w*r*r
                    cross[l]+=w*r*(1-r)
                v=roots[0] if a>0 else o
                z=1-roots[-1] if b>0 else o
                f[i]+=2*v-v*v+z*z-.5
                f[i+1]+=2*z-z*z+v*v-.5
            for j in (2,4):
                f[j-1]+=f[j]/2; f[j+1]+=f[j]/2
            rhs={j:err[l]-f[j] for l,j in enumerate(h)}
            if max(abs(r) for r in rhs.values())<mp.mpf('1e-37'):return y
            for i,j in zip(h,h[1:]):
                ratio=cross[i]/diag[i]
                diag[j]-=ratio*cross[i];rhs[j]-=ratio*rhs[i]
            d=o
            for j in reversed(h):
                d=(rhs[j]-cross[j]*d)/diag[j]
                y[j]+=d
        raise ValueError('Newton limit')
    base={j:m[j]*mp.mpf('.1875') for j in h}
    base[5]=mp.mpf('.235');base[3]=M[4]-base[5]-mp.mpf('.012')
    base[1]=M[2]-base[3]-mp.mpf('.002')
    y=solve(base,.09375*pN,[o]*len(h))
    print('interior',mp.nstr(y[1],32),mp.nstr(y[3],32),flush=True)
    verts=[]
    for k,t in enumerate([o,mp.mpf('.16')*pN]):
        err=[mp.mpf(offset)*(-1)**(l+len(h)+k+1) for l in range(len(h))]
        verts.append(solve(y.copy(),t,err))
    return dict(n=n,active=[2,4],tail='slow',
                bounds={str(j):[mp.nstr(v,digits-5) for v in sorted(q[j] for q in verts)] for j in h})

if __name__=='__main__':
    print(screen(P),flush=True)
    b=two()
    d=verify(P,b,384,135)
    print(d)
    print(json.dumps(b))
