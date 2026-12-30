"""Optional mpmath Newton proposals. Every answer needs independent gap verification."""
from mpmath import mp
from gap import verify_gap,parse,prepare,ctx
import json
def fit(poles,b,n=42,digits=75,offset='1e-22',affine=False):
    mp.dps=digits
    def number(q):return mp.mpf(q.numerator)/q.denominator
    raw=[(number(r),sum(number(a)*mp.mpf(2)**z for a,z in terms)) for r,terms in parse(poles)]
    lam=[r for r,A in raw]
    am=[A*mp.exp(-(r-lam[0])*b)/raw[0][1] for r,A in raw]
    o=mp.mpf(0)
    cur=[[(t,a*mp.exp(-t*j)/t**2,mp.expm1(-t)) for t,a in zip(lam,am)] for j in range(n+1)]
    m=[sum(c*(1-(1+t)*(1+u)) for t,c,u in r) for r in cur]
    M=[o]+[m[i-1]+sum(c*(t+u) for t,c,u in cur[i]) for i in range(1,n+1)]
    h=[0]+list(range(2,n))
    I=[1];links=[0,1]
    pN=sum(t*t*c for t,c,u in cur[n])
    prev=sum(a*mp.exp(t)*(1-(1+t)*mp.exp(-t))/t**2 for t,a in zip(lam,am))
    cap=16*m[0]/prev
    slope=o
    if affine:
        slope=2/prev
        q=cap/16;L=1+lam[-1]
        m2,m3=[sum(a*mp.exp(t*j)*(1-(1+t)*mp.exp(-t))/t**2 for t,a in zip(lam,am)) for j in (2,3)]
        T=(32*L*(16*m2/m3)**2)**(mp.mpf(1)/3)
        cap=T*T+25*q*q+(6*q)**4+10*q/(1-5*q)*(10*q+6*L*T+200*L*L*q*q)
    # reduced Hessian is tridiagonal
    def solve(y,term,force,err):
        for step in range(32):
            x=[o]*(n+1);x[n]=term
            for j in h:x[j]=y[j]
            for j in I:x[j]=(x[j-1]+x[j+1]-M[j])/2
            f=[o]*(n+1);diag=[o]*(n+1);cross=[o]*(n+1)
            for i in range(n):
                
                l=i if i not in I else i-1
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
                    r=(t+i-l)/(2 if i in links else 1)
                    w=2/abs(sl)
                    diag[l]+=w*(1-r)**2
                    diag[l+(2 if i in links else 1)]+=w*r*r
                    cross[l]+=w*r*(1-r)
                v=roots[0] if a>0 else o
                z=1-roots[-1] if b>0 else o
                f[i]+=2*v-v*v+z*z-.5
                f[i+1]+=2*z-z*z+v*v-.5
            diag[0]+=slope
            f[0]+=slope*x[0]+force-mp.mpf('.5')
            for j in I:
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
    base[2]=mp.mpf('.118');base[0]=M[1]-base[2]-mp.mpf('.006')
    y=solve(base,mp.mpf('.09375')*pN,cap/2,[o]*len(h))
    verts=[]
    for phase in [0,1]:
        t=mp.mpf('.16')*pN if (len(h)+phase)%2 else o
        err=[mp.mpf(offset)*(-1)**(l+phase+1) for l in range(len(h))]
        verts.append(solve(y.copy(),t,cap if not phase else (-cap if affine else o),err))
    return dict(affine=affine,start=b,length=n,active=[1],tail='slow',
                bounds={str(j):[mp.nstr(v,digits-5) for v in sorted(q[j] for q in verts)] for j in h})

if __name__=='__main__':
    p=[('.001',1),(43,1,62000000000)]
    w=fit(p,999444759)
    print(verify_gap(p,[w]))
    print(json.dumps(w))
