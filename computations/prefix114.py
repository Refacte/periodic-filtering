"""Validated finite jet estimates for the regular physical branch.
Python 3.12, python-flint. Start in edition root and leave assertions on.
"""
from pathlib import Path
from flint import arb as B, arb_series as S, ctx
import cycle104 as cy
def require(ok,*msg):
    if not ok: raise ArithmeticError(msg)
def sh(v,k=1):
    require(v.prec>k and all(v[i].contains(0) for i in range(k)),k)
    return S([v[i] for i in range(k,v.prec)],prec=v.prec-k)
def mid(v):
    require(v.prec>=ctx.cap)
    return S([t.mid() for t in v.coeffs()[:ctx.cap]])
def norm(v):
    require(v.prec>=ctx.cap)
    return sum(map(abs,v.coeffs()[:ctx.cap]),B(0)).upper()
def subst(v,r):
    require(v.prec>=ctx.cap)
    return S([c*r**j for j,c in enumerate(v.coeffs()[:ctx.cap])])
def chart(L,K):
    # Raw recurrence retained literally, transparent high precision bracket.
    src=Path("rawlog103.py").read_text(encoding="utf-8-sig")
    src=src[src.index('    one=S'):src.index('    return [T[2*k+1]')]
    ns=dict(S=S, B=B, ctx=ctx,check=require)
    exec('def raw(N,cap,a0):\n'+src.replace("ns['a']","a0")+'    return alpha,A,T\n',ns)
    a0,_,_=cy.roots(580)
    ctx.cap=L+K+12
    # raw requests order 2*N+3
    a,A,T=ns['raw']((L-3)//2,ctx.cap,a0)
    # Direct cycle in epsilon by the same regular triangular system.
    src=Path("cycle104.py").read_text(encoding="utf-8-sig")
    src=src[src.index('    d0 = S([A.tanh()])'):src.index('    result = dict(alpha0=')]
    # use Z=+s^2 so the width coefficient is real and flip the output signs.
    ns=vars(cy).copy()
    exec('def beta(N,A,a,s,u,Z):\n'+src+'    return beta\n',ns)
    m=(L-1)//2+K+4
    ctx.cap=2*m+4
    t=S([0,1]); u=t*t
    g=cy.zeta(a0+t);g[0]=0
    be=ns['beta'](m,a0,a0+g.reversion()(u),t,u,u)
    ctx.cap=m+1
    ep=S([0,1])
    b=S([(-1)**i*be[2*i] for i in range(m+1)])
    he=S([B(1)/(i+1) for i in range(m+1)])
    ell=(b/(he*T[3])).sqrt()
    out=[[S([]) for j in range(L+1)] for _ in range(2)]
    pw=S([1])
    for i in range(1,L+1):
        pw=pw*ell
        c=pw
        for j in range(i,L+1,2):
            if i!=j:
                k=(j-i)//2
                c=c*(-i*b-(k-1))/(he*k)
            out[0][j]+=c*A[i]
            out[1][j]+=c*T[i]
    for U in out:
        for j in range(1,len(U)):
            U[j]=sh(U[j],(j-1)//2)
    return a,he,sh(2*b-1)/he,b,ell,out
def initial(K,L,r):
    a,he,sig,b,ell,out=chart(L,K)
    ctx.cap=K+2
    e=S([0,1])
    # Decimals are a proposal only.
    trial=S([0]+[B(x.split()[1]) for x in Path('trial108/coeff108-1150.txt').read_text().splitlines()[:K+1]])
    l=(ell/ell[0]).log()+b*he.log()
    y=sh(2*(l-trial))/he
    ctx.cap=K+1
    return [subst(q,r) for q in [a,he,sig,b,ell,y]],[[subst(q,r) for q in row] for row in out]

def mnorm(M):
    return max((norm(M[0])+norm(M[1])).upper(),(norm(M[2])+norm(M[3])).upper())
def mm(M,N):
    a,b,c,d=M
    p,q,r,s=N
    return (a*p+b*r,a*q+b*s,c*p+d*r,c*q+d*s)
def mv(M,v):
    a,b,c,d=M;x,y=v
    return a*x+b*y,c*x+d*y
def inv(M):
    a,b,c,d=M
    z=1/(a*d-b*c)
    return d*z,-b*z,-c*z,a*z
def vn(v):return max(map(norm,v))
def mmid(v):return tuple(map(mid,v))
def poly(row,x):
    a,b=S([]),S([])
    for c in row[::-1]:
        b=b*x+a; a=a*x+c
    return a,b
def seed(N,he,sig,y,out,r):
    # Exact equation R=0 in epsilon jets. Evaluate log1p(h*u)/h by Taylor.
    h=S([0,r])*he
    u=mid(y+N)
    def res(u):
        z=-h*u
        v=S([])
        for k in reversed(range(ctx.cap)):v=v*z+B(1)/(k+1)
        return u*v+sig*((1+h*u)/u).log()-y-N
    for _ in range(8):u=mid(u-res(u)*(1+h*u)/(1-sig/u))
    require(norm(res(u))<B('1e-210'))
    require(norm(u-N)<B(N)/50)
    s=(-1)**N*u.rsqrt()
    ds=-s*(1+h*u)/(2*(u-sig))
    (A,dA),(T,dT)=(poly(row,s) for row in out)
    require(all(sum(norm(c)*B('.23')**i for i,c in enumerate(row))<1 for row in out))
    require(all(sum(sum(abs(t) for t in c.coeffs()[1:])*B('.04')**i
               for i,c in enumerate(row))<B('.02')*r for row in out))
    return (A,T),(dA*ds,dT*ds)

def delayed(x,a,c,R):
    A,T=x; w=1+A
    f,fw,ft,_,_=calc(w,T,a,c,2)
    return ((2-c)*A+w*T,R*f),(2-c+T,w,R*fw,R*ft)
def curr(x,a,c):
    A,T=x; w=1+A
    f,fw,ft,_,_=calc(w,T,a,c,-2)
    return ((2+c)*A-w*T,f),(2+c-T,-w,fw,ft)
def prev(G,F,T,a,c):
    T=-T
    for _ in range(12):
        v=2+c-T;w=(2+c-G)/v
        f,fw,ft,_,_=calc(w,T,a,c,-2)
        step=mid((f-F)/(ft+fw*w/v))
        T=mid(T-step)
        if norm(step)<B('1e-112'):break
    return mid((2+c-G)/(2+c-T)-1),T
def final(G,F,T,a,c):
    v=2+c-T;w=(2+c-G)/v
    f,fw,ft,g,b=calc(w,T,a,c,-2)
    p=c-T;H=a*g-b;Z=p*p+w*w-4
    D=v*ft+w*fw
    Dw=2*p*(a*a*w*b-H/w)+a*(H*Z/w+2*w*b)
    Dt=-2*H+2*p*a*H+a*a*b*Z-2*p*a*b+Dw*w/v
    return (f-F,D),(-fw/v,-Dw/v,D/v,Dt)
def certify(data,out,N,K,L,r):
    from fold105 import calc as fc
    global calc
    calc=fc
    ctx.prec=850
    a,he,sig,b,ell,y=data
    require(r*N*norm(he)<B('.00015') and norm(a-a[0].mid())<2*r and norm(sig)<2 and norm(y)<2)
    c=1-2/(1+(2*a).exp());R=(-4*a).exp()
    P=(S([1]),S([1]),S([c[0]]),S([c[0]-2*a[0]]))
    require(mnorm(P)<3 and mnorm(inv(P))<3)
    x,dx=seed(N,he,sig,y,out,r)
    tail=B(10)**9*N*(B('1.02')/(B('.20')*B(N).sqrt()))**(L+1)
    require(tail<B('1e-183'))
    print('PASS tail majorant below 1e-183 at',N,flush=True)
    require(vn(dx)<2)
    require(all(vn([w-mid(w) for w in pair])<B('1e-205') for pair in (x,dx)))
    radii=[B(0),B(10)**-102]
    errs=[10*tail+B('1e-200')+B('1e6')*d*d for d in radii]
    x=mmid(x);dx=mmid(dx)
    for i in range(N-1,0,-1):
        (G,F),B1=delayed(x,a,c,R)
        t=prev(G,F,x[1],a,c)
        (g,f),C=curr(t,a,c)
        require(vn(t)<2 and norm(1/(1+t[0]))<10,i)
        I=inv(C)
        require(mnorm(I)<1000 and mnorm(B1)<1000,i)
        U=mm(inv(P),mm(I,mm((-B1[0],-B1[1],B1[2],B1[3]),P)))
        a1,a2=mv(B1,dx)
        dt=mv(I,(-a1,a2))
        require(vn(dt)<2 and vn([q-mid(q) for q in dt])<B('1e-205'),i)
        require((C[0][0]*C[3][0]-C[1][0]*C[2][0])<B('-.00001') and
                abs(t[1][0])<B('1.359') and t[0][0]>B('-.99'),i)
        require(vn((g+G,f-F))<B('1e-205'),i,vn((g+G,f-F)))
        require(mnorm(U)<1000)
        E=[B('1e-199')+B('1e19')*(d+v)**2 for d,v in zip(radii,errs)]
        require(all(2*w<=d+v for w,d,v in zip(E,radii,errs)),i)
        one=[mnorm(U)*v+2*w for v,w in zip(errs,E)]
        if i%2==0:
            pair=mnorm(mm(U,last))
            cur=[min(q,pair*v+mnorm(U)*2*z+2*w)
                 for q,v,z,w in zip(one,older,saved,E)]
        else:
            older,saved,last=errs,E,U
            cur=one
        require(all(z<B('1e-30') for z in one),i,max(one))
        errs=cur

        x=mmid(t);dx=mmid(dt)
    (G,F),B1=delayed(x,a,c,R)
    Gy,Fy=mv(B1,dx)
    T=S([B('.88048')])
    for _ in range(10):
        (_,D),(_,_,_,Dt)=final(G,F,T,a,c)
        T=mid(T-D/Dt)
    (f,D),(g1,g2,t1,t2)=final(G,F,T,a,c)
    M=(g1*Gy-Fy,t1,g2*Gy,t2)
    require(errs[0]<B('1e-168') and errs[1]<B('1e-168'),errs)
    require(vn((f,D))<B('1e-104') and mnorm(inv(M))<10)
    require(norm(T)<1 and norm(1/(2+c-T))<1 and norm((2+c-G)/(2+c-T))<B('2.1'))
    require(B('1.8213')<y[0]<B('1.8214') and B('.88')<T[0]<B('.881'))
    # Exact transfer of uncertainty x_1 through the eliminated pair.
    H=mm((g1,S([-1]),g2,S([])),B1)
    require(mnorm(H)<1000 and mnorm(B1)<100)
    require(norm(he)<B('1.001'))
    print('PASS finite regular chain, terminal slopes, negative determinants and stationary inverse')
    print('PASS both propagated bounds at site 1 below 1e-168')
    trial=Path('trial108/coeff108-1150.txt').read_text().splitlines()
    corr = he*mv(inv(M),(f,D))[0]/2
    require(corr.prec>=K+1)
    for j in range(1,K+2):
        z=B(trial[j-1].split()[1])+ (corr[j-1]+B(0,B('3e-164')))/r**(j-1)
        require(((-1)**j if j<=2 else (-1)**(j+1))*z>0,j,z)
        print('B',j,z.str(11))
    print('PASS eventual phase fails at every order 3 through',K+1)
if __name__=='__main__':
    N,K,L,r=2450,24,199,B(2)**-24
    require(N%2==0 and L%2==1)
    lines=Path('trial108/coeff108-1150.txt').read_text().splitlines()
    require([int(x.split()[0]) for x in lines[:K+1]]==list(range(1,K+2)))
    data,out=initial(K,L,r)
    print('PASS degree 199 and mesh 24 chart construction',flush=True)
    certify(data,out,N,K,L,r)
