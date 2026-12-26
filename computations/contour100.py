'''Verified complex continuation on compact rectangles. See Contour100.md.'''
from pathlib import Path
from flint import arb as B, acb as C, acb_series as P, ctx
import math,cmath
class Retry(Exception):pass
def need(ok,*v):
    if not ok:raise Retry(v)
def setup():
    global a,ch,r,rho,F,T,N,D,mult,half,rad,tail,zero
    ns={}
    exec(Path('profiles99.py').read_text().split("f,g=solve(210)")[0],ns)
    F,T=ns['solve'](60)
    a,ch,r,rho=[ns[v] for v in ('a','chi','r','rho')]
    ctx.prec=300
    D=30;N=23;ctx.cap=D
    rad=5
    mult=[B(rad)**j for j in range(D)]
    tail=B('1e5')*B(rad)**(-D)*rad/(rad-1)
    zero=P([0])
def norm(z):
    return sum(map(abs,z.coeffs()),B(0)).upper()
def fine(z):
    return P([v.mid() for v in z.coeffs()])
def norm5(z):
    return sum((b*abs(v) for b,v in zip(mult,z.coeffs())),B(0)).upper()
def variation(z):
    return sum(map(abs,z.coeffs()[1:]),B(0)).upper()
def seed(y,h,k):
    # expansion for u=y+rho log u, principal large root
    ctx.cap=D
    need(y.real-rad*h>=16 and y.real-h>=20)
    x=P([y,h])
    u=P([y+rho*y.log()])
    for i in range(8):
        u=fine(u-(u-rho*u.log()-x)/(1-rho/u))
    u0=u[0]
    need(abs(u0-rho*u0.log()-y)<B('1e-65') and u0.real>24)
    q=[u0+C(B(0,'1e-63'),B(0,'1e-63'))]
    for n in range(1,D):
        q.append((h*q[n-1]-sum(i*q[i]*q[n-i] for i in range(1,n)))/(n*(q[0]-rho)))
    j=k*P(q).rsqrt()
    def ev(f):
        p=P([f[-1]])
        for v in reversed(f[:-1]):p=p*j+v
        need(norm(p-fine(p))<B('1e-29'))
        return fine(p)
    return ev(F),ev(T)
def one(A,T):
    h=1+A
    v=a*h
    p=(a*T+v).exp()
    m=(a*T-v).exp()
    e=(p+m)/2
    b=(p-m)/(2*h)
    d=(a*e-b)/h
    return e,b,d
def delayed(A,T):
    e,b,d=one(A,T)
    u=e+(2+ch-T)*b
    return (2-ch)*A+(1+A)*T,r*u,2-ch+T,1+A,-r*(a*(1+A)*b+(2+ch-T)*d),-r*(a*u-b)
def current(A,T,G,U):
    e,b,d=one(A,T)
    v=ch-2-T
    f=e+v*b
    return (2+ch)*A-(1+A)*T+G,f-U,2+ch-T,-(1+A),a*(1+A)*b+v*d,a*f-b
def newton(A,T,G,U):
    q,w,j,k,l,m=current(A,T,G,U)
    det=j*m-k*l
    return (A-(m*q-k*w)/det),(T-(j*w-l*q)/det)
def init(y,sign):
    x=complex(y)
    if x.real>2.35:
        u=x+1.88*cmath.log(x)
        for i in range(6):u=x+1.88*cmath.log(u)
        v=sign/cmath.sqrt(u)
        return C(2.1*v),C(1.56*v+.22*v*v)
    if sign>0:
        v=cmath.sqrt(x-1.821)
        return C(1.07-.255*v),C(.88-.23*v)
    return C(-.8),C(-.7)
def propose(y,k,G,U):
    A,T=init(y,k)
    for i in range(15):
        H,K=newton(A,T,G[0],U[0])
        if abs(A-H)+abs(T-K)<1e-22:break
        A,T=H.mid(),K.mid()
    else:raise Retry(('center',y,k))
    A,T=P([H.mid()]),P([K.mid()])
    for j in [2,4,8,16,D]:
        ctx.cap=j
        # lift to full precision despite truncated input
        A,T=newton(P(A.coeffs()),P(T.coeffs()),G,U)
        A,T=fine(A),fine(T)
    ctx.cap=D
    return A,T
def solve(y,k,A,T,old,trace=False):
    G,U,g,h,u,v=delayed(A,T)
    X,Y=propose(y,k,G,U)
    need(norm5(A)<2 and norm5(T)<2 and norm(A)<1.35 and norm(T)<1.35)
    need(norm(X)<1.35 and norm(Y)<1.35 and norm5(X)<2 and norm5(Y)<2,'large',y,norm5(X),norm5(Y))
    L,R,b,c,d,e=current(X,Y,G,U)
    b0,c0,d0,e0=b[0],c[0],d[0],e[0]
    det=b0*e0-c0*d0
    errs=[]
    for m,n in [(e0/det,-c0/det),(-d0/det,b0/det)]:
        normI=abs(m)+abs(n)
        rem=tail*normI
        def col(B1,C1):return m*B1+n*C1
        res=norm(col(L,R))+rem
        damp=variation(col(b,d))+variation(col(c,e))+2*rem
        gain=norm(col(g,u))+norm(col(h,v))+2*rem
        errs.append((res,gain,damp,normI))
    R0=max((e[0]+e[1]*old).upper() for e in errs)
    K=max(e[2].upper() for e in errs)
    M=max(e[3].upper() for e in errs)
    need(K<.79,'damping',y,K)
    W=(R0/(1-K)*B('1.04')+B('1e-22')).upper()
    need(old<=B("1e-8"))
    # exact functions have row variation from both variables under a small ball
    need(W<B('1e-5') and max(W.upper(),old.upper())**2*1000*M<B('.035')*(1-K)*W,'err',y,W,K,M)
    if trace:print(round(float(y.real),2),k,'K %.3g, M %.3g, err %.3g, gain %.3g'%(float(K),float(M),float(W),float(max(e[1] for e in errs))))
    need(W<B('1e-8') and K+M*B('5e-5')<.95,'margin',W)
    return X,Y,W

def mapJ(A,T):
    h=1+A
    b=a*h
    p=b.exp()
    q=(-b).exp()
    w=(p-q)/(2*b)
    return (h*h+(ch-T)**2-4)*w+2*(ch-T)*((p+q)/2-w)/a
def val(z,p):
    w=C(0)
    for b in reversed(p.coeffs()):w=w*z+b
    return w
def bounds(p,h,E):
    return sum(j*(j-1)*abs(v)*B('.8')**(j-2) for j,v in enumerate(p.coeffs()) if j>=2)/h**2+50*E/h**2

def check(p,q,h):
    # restrict polynomial to subdisk
    from flint import acb_poly as Poly
    return P(Poly(p.coeffs())(Poly([q,h])).coeffs())
class Tile:
    def __init__(self,x,y,d,k,z):
        self.x=x;self.y=y;self.d=d;self.k=k
        self.c=C(x+d/2,y+d/2);self.h=B(d)*B(7)/8
        self.A,self.T,self.err=z
    def at(self,z):
        w=(z-self.c)/self.h
        need(abs(w)<B('.82'))
        return val(w,self.A),val(w,self.T)
    def check(self,other,z):
        a,t=self.at(z);b,u=other.at(z)
        need(abs(a-b)+abs(t-u)<B('1e-8'),'seam',z)
    def children(self):
        e=self.d/2
        for x in (self.x,self.x+e):
            for y in (self.y,self.y+e):
                q=(C(x+e/2,y+e/2)-self.c)/self.h
                need(abs(q)+B('.5')<1)
                A=check(self.A,q,B('.5'));T=check(self.T,q,B('.5'))
                yield Tile(x,y,e,self.k,(A,T,self.err))
def layer(v):
    x=v.x-1;y=v.y;d=v.d;k=-v.k
    if x==1 and k<0 and d>.5:pass
    elif x<1.5 and k<0:return
    elif k>0 and y<1/128 and x<1.828125 and x+d>1.8125:
        if d<=1/128:return
    else:
        try:
            yield Tile(x,y,d,k,solve(v.c-1,k,v.A,v.T,v.err))
            return
        except Retry as e:
            if d<1/4096:raise
    for w in v.children():
        yield from layer(w)
def match(L,R):
    # all shared subedges
    for a in L:
        for b in R:
            if a.x+a.d==b.x:
                p=max(a.y,b.y);q=min(a.y+a.d,b.y+b.d)
                if p<q:a.check(b,C(b.x,(p+q)/2))
            if a.y+a.d==b.y:
                p=max(a.x,b.x);q=min(a.x+a.d,b.x+b.d)
                if p<q:a.check(b,C((p+q)/2,b.y))
def root(k):
    L=[]
    for j in range(26):
        h=B(7)/8
        A,T=seed(C(N+1.5,j+.5),h,k)
        need(norm5(A)<2 and norm5(T)<2)
        L.append(Tile(N+1,j,1,k,(A,T,B('2e-16'))))
    return L
def cart(k,verbose=False):
    L=root((-1)**N*k);M=root(-(-1)**N*k)
    ns=[]; net={}
    net[(N,1)]=L;net[(N,-1)]=M
    for i in range(N-1,-1,-1):
        B0=[w for v in L for w in layer(v)]
        C0=[w for v in M for w in layer(v)]
        match(B0,B0);match(B0,M)
        match(C0,C0);match(C0,L)
        ns.append(len(B0)+len(C0))
        if verbose:print(i,len(B0),len(C0),flush=True)
        net[(i,1)]=B0;net[(i,-1)]=C0
        if i==0:return net,ns
        L,M=B0,C0

def find(L,z):
    for v in L:
        if float(v.c.real)-v.d/2<=float(z.real)<=float(v.c.real)+v.d/2 and v.y<=float(z.imag)<=v.y+v.d:return v
    raise Retry(("missing",z))
def local(net,x,z,h,k,i=0):
    yy=C(x,z)
    A,T=seed(yy+N-i,h,k*(-1)**(N-i))
    need(norm5(A)<2 and norm5(T)<2)
    E=B('2e-16')
    for j in range(N-1,i-1,-1):
        w=yy+j-i
        A,T,E=solve(w,k*(-1)**(j-i),A,T,E)
        if net is not None:
            a0,t0=find(net[j,k*(-1)**i],w).at(w)
            need(abs(A[0]-a0)+abs(T[0]-t0)<B('1e-8'))
    return A,T,E
def collar(L):
    x=B(233)/128
    # disk radius 3/256 around y0
    H=B(1)/8
    A,T,E=local(L,x+1,0,H,-1,1)
    G,U,*_=delayed(A,T)
    z=B(3)/256/H
    def data(z,p):
        e=sum(abs(v)*z**i for i,v in enumerate(p.coeffs()) if i)
        E0=10*E+tail
        e1=(sum(i*abs(v)*z**(i-1) for i,v in enumerate(p.coeffs()) if i>1)+E0*2)/H
        need(abs(p[0].imag)+abs(p[1].imag)<B('1e-38'))
        return (p[0]+C(B(0,e+E0),B(0,e+E0)),p[1]/H+C(B(0,e1),B(0,e1)))
    g,g1=data(z,G);u,u1=data(z,U)
    q=P([B('.88'),B('.05')])
    h0=(q-G[0])/(2+ch-q)
    f=current(h0,q,G[0],U[0])[1]
    h1=(q-g)/(2+ch-q)
    fy=-current(h1,q,g,u)[4]*g1/(2+ch-q)-u1
    J=mapJ(h1,q)
    q2=f[2].mid()
    m=f-P([0,0,q2])
    dm=sum(i*abs(v) for i,v in enumerate(m.coeffs()))
    dy=sum(i*abs(v) for i,v in enumerate(fy.coeffs()))
    # Cauchy at t radius .25 for scalar f,J and f_y. Using centers within 1e-9.
    need(E<B('1e-11') and abs(g)<B('1.2') and abs(g1)<1 and abs(u)<1 and abs(u1)<1)
    need(q2.real>B('.006') and abs(q2)<B('.0062') and abs(q2.imag)<B('1e-8'))
    need(norm(m)+norm(fy)*z*H<B('.0027') and dm+dy*z*H<B('.0025'))
    need(fy[0].real+variation(fy)<B('-.10'))
    need(J[1].real-sum(i*abs(v) for i,v in enumerate(J.coeffs()) if i>=2)>B('.16'))
    # a single stationary point in scaled disk of radius .04
    t=B('.04')
    need(sum(i*abs(v)*t**(i-1) for i,v in enumerate(m.coeffs()) if i)+dy*z*H<B('.00035'))
    need(sum(abs(v)*t**i for i,v in enumerate(f.coeffs()) if i)<B('.00002'))
    need(B('.00013')<f[0].real<B('.000133'))
    # certified on [233/128,233/128+.002]
    if L is not None:
        w=C(B(117)/64)
        A,Q=find(L[0,1],w).at(w)
        need(B('.84')<Q.real<B('.879') and abs(Q.imag)<B('1e-8'))
    print('PASS simple real fold, lower branch and sign on short cut')

def ray(net,x,k):
    t=j=0;z=0;n=0
    while z<26:
        h=min((1+z)/8,1,26-z)
        # dyadic widths
        h=2.0**math.floor(math.log2(h))
        while True:
            try:
                A,T,E=local(net,x,z+h/2,B(h)*5/8,k)
                J=mapJ(A,T)
                break
            except Retry as er:
                if h<1e-4:raise
                h/=2
        t+=bounds(T,B(h)*5/8,E)*h
        j+=bounds(J,B(h)*5/8,200*E+tail)*h
        n+=1;z+=h
    print('PASS ray',k,n,'disks')
    if k==1:
        A,T,E=local(net,1,0,B('.1'),1)
        J=mapJ(A,T)
        need(-T[0].imag-E>B('.21') and -J[0].imag-200*E-tail>B('.92'))
        need(T[1].imag>E and J[1].imag>200*E+tail)
    return t,j
def cut(net):
    totals=[B(0)]*4
    for v in net[0,1]:
        if v.y or v.x>=1.8125:continue
        T,J=v.T,mapJ(v.A,v.T)
        for m,p in enumerate((T,J)):
            er=v.err if not m else 200*v.err+tail
            ds=sum(i*abs(a)*B('.82')**(i-1) for i,a in enumerate(p.coeffs()) if i)
            n=16
            for i in range(n):
                x=B(v.x)+B(v.d)*i/n
                h=B(v.d)/n
                w=(x+h/2-v.c)/v.h
                b=-val(w,p).imag-er-h*ds/(2*v.h)
                need(b>0)
                for s in (3,4):
                    if s==4 and v.x<1.5:continue
                    totals[m+2*(s-3)]+=h*b*s*s*((x-B('1.5'))*s).exp()
    need(min(v.lower() for v in totals[0::2])>B('.75') and min(v.lower() for v in totals[1::2])>B('3.2'))
    print('PASS cut lower bounds .75 and 3.2')
    return totals
def run():
    setup()
    net,ns=cart(1)
    print('PASS analytic rectangles',sum(ns),'tiles')
    collar(net)
    totals=cut(net)
    a0,j0=ray(net,1,1)
    a1,j1=ray(net,1.5,-1)
    need(a0<B('.2') and j0<B('.8'))
    need(a1<B('.56') and j1<B('1.90'))
    need(min(v.lower() for v in totals[0::2])>B('.75') and min(v.lower() for v in totals[1::2])>B('3.2'))
    print('PASS inversion dominance for s >= 3')
if __name__=='__main__':run()
