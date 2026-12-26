"""Finite orbit diagnostic for nonlog terms, not an infinite-tail proof.
Working coefficients are repeatedly recentered, with no interval guarantee.
"""
from flint import arb as B, arb_series as S, ctx
from pathlib import Path
import signs104 as sw
def pt(z):return S([x.mid() for x in z.coeffs()])
def tail(z,k=1):return S(z.coeffs()[k:])
def need(condition):
    if not condition:raise ArithmeticError()
def raw(M,L):
    # Retain both arrays in the scaled raw recurrence.
    src=Path('rawlog103.py').read_text().split('def test(')[0]
    src=src[:src.index('    ns={}')]+'    cen=sw.critical()\n    ctx.cap=cap='+str(L+2*M+10)+'\n'+src[src.index('    one=S'): ]
    src=src.replace("alpha=S([ns['a']])","alpha=S([cen])")
    src=src.replace("    return [T[2*k+1]/T[3]**k for k in range(N+2)]","    return alpha,A,T")
    ns={'sw':sw}
    exec(src,ns)
    return ns['raw'](M)
def setup(M,L,prec):
    ctx.prec=prec
    _,R=sw.root()
    n=M+L+6
    x,w,k=sw.trial(R,2*n+4)
    m=sw.mult(x,w,k)
    u=S([0,0,1])
    b=pt(-tail((1+R*u*(2-u)).log(),2)/tail(m.log(),2))
    ctx.cap=n
    e=S([0,1])
    beta=pt(S([b[2*i] for i in range(n)])(1-(1+e/R).sqrt()))
    x,A,T=raw(M,L)
    ctx.cap=n-2
    e=S([0,1])
    he=tail(-(1-e).log())
    ell=pt((beta/(he*T[3])).sqrt())
    # For degree j=i+2k pull out epsilon^(-floor((j-1)/2)).
    out=[[S([]) for j in range(2*M+2)] for _ in range(2)]
    lp=S([1])
    ih=pt(1/he)
    for i in range(1,2*M+2):
        lp=pt(lp*ell)
        c=lp
        for j in range(i,2*M+2,2):
            if i!=j:
                k=(j-i)//2
                c=pt(c*ih*(-i*beta-(k-1))/k)
            out[0][j]+=c*A[i]
            out[1][j]+=c*T[i]
    for U in out:
        for j in range(1,len(U)):
            U[j]=pt(tail(U[j],(j-1)//2))
    # Endpoint power-series data in epsilon. Keep headroom for division by h.
    ctx.cap=L+3
    return pt(x),pt(he),pt((2*tail(beta))/he),pt(beta),pt(ell),out

def poly(f,u):
    v,d=S([]),S([])
    for c in f[::-1]:
        d=d*u+v
        v=v*u+c
    return pt(v),pt(d)
def terminal(Y,N,he,sigma,out):
    e=S([0,1])
    h=e*he
    u=Y+N
    for i in range(10):
        a=1+h*u
        F=pt(tail(a.log())/he+sigma*(a/u).log()-Y-N)
        u=pt(u-F*a/(1-sigma/u))
    xi=pt((-1)**N*u.rsqrt())
    dx=pt(-xi*(1+h*u)/(2*(u-sigma)))
    (A,dA),(T,dT)=(poly(g,xi) for g in out)
    return A,T,pt(dA*dx),pt(dT*dx)
def calc(w,T,a,c,i):
    p=(a*(T+w)).exp()
    q=(a*(T-w)).exp()
    g=(p+q)/2;b=(p-q)/(2*w)
    v=c+i-T
    j=g+v*b
    dw=a*w*b+v*(a*g-b)/w
    dt=a*j-b
    return j,dw,dt,g,b
def march(y,N,data,keep):
    a,he,sigma,beta,ell,out=data
    ctx.cap=keep+3
    y=S(y.coeffs())
    A,T,Ay,Ty=terminal(y,N,he,sigma,out)
    ctx.cap=keep
    c=pt(1-2/(1+(2*a).exp()))
    r=pt((-4*a).exp())
    for j in range(N-1,-1,-1):
        g,gw,gt,_,_=calc(1+A,T,a,c,2)
        G=pt((2-c)*A+(1+A)*T)
        Gy=pt((2-c+T)*Ay+(1+A)*Ty)
        F=pt(r*g)
        Fy=pt(r*(gw*Ay+gt*Ty))
        if j==0:break
        T=-T
        for i in range(10):
            v=2+c-T
            w=(2+c-G)/v
            f,fw,ft,_,_=calc(w,T,a,c,-2)
            z=pt((f-F)/(ft+fw*w/v))
            T=pt(T-z)
            if max(abs(x.mid()) for x in z.coeffs()+[B(0)])<B('1e-38'):break
        v=2+c-T
        w=(2+c-G)/v
        f,fw,ft,_,_=calc(w,T,a,c,-2)
        A=pt(w-1)
        Ty=pt((Fy+fw*Gy/v)/(ft+fw*w/v))
        Ay=pt((w*Ty-Gy)/v)
    T=S([B('.88048')])
    for i in range(10):
        v=2+c-T
        w=(2+c-G)/v
        f,fw,ft,g,b=calc(w,T,a,c,-2)
        p=c-T
        h=g*a-b
        u=a*g+a*w*b*w/v
        z=a*b+h/v
        D=v*ft+w*fw
        Dp=-2*h+2*p*(a*u-z)+a*z*(p*p+w*w-4)+a*b*(-2*p+2*w*w/v)
        T=pt(T-D/Dp)
    v=2+c-T
    w=(2+c-G)/v
    f,fw,ft,_,_=calc(w,T,a,c,-2)
    res=pt(y+(f-F)/(fw*Gy/v+Fy))
    need(res.prec>=keep)
    return res
def evaluate(data,L,N):
    a,he,sigma,beta,ell,out=data
    base=B('1.821343053479276515829064037730827029239002918018286060')
    y=S([base])
    for j in range(8):
        n=min(L+1,2**(j+1))
        y=march(y,N,data,n)
        if n==L+1:break
    ctx.cap=L+1
    h=S([0,1])*he
    F=pt((ell/ell[0]).log()+beta*he.log()-h*y/2)
    return y,F

if __name__=='__main__':
    L=40
    # This is a stress computation only. Independent lengths use a common jet.
    data=setup(56,L,920)
    rows=[evaluate(data,L,n) for n in (150,230,340)]
    print('DIAGNOSTIC finite shifts 150 230 340, jet degree 113, order 40')
    for j in range(1,L+1):
        v=rows[-1][1][j]
        values=[float(R[1][j]) for R in rows]
        err=max(abs(t/values[-1]-1) for t in values)
        need((-1)**j*v<0 if j>2 else (-1)**j*v>0)
        if j<=6 or j%4==0: print('B',j,format(values[-1],'.13g'),'relative spread below',next(str(10.**(-p)) for p in (14,12,10,8,6,4,2,0) if err<10.**(-p)))
    need(abs(rows[-1][1][2]-B('.301495508838883900638210149703336386269'))<B('1e-36'))
    print('DIAGNOSTIC beta removed. Slope check',format(float(rows[-1][0][1]),'.16g'))
    print('DIAGNOSTIC not a tail enclosure or a convergence test')
