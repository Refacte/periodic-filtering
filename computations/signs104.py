"""Weighted absolutely summable series certificate for every log sign.
Run with python-flint 0.9.0. Read Signs104.md for equations, the exact
low coefficients, back division, norms and the fixed point argument.
The floating and formal Newton steps in trial supply proposals only.
"""
from flint import arb_poly as P, arb as B, arb_series as S, ctx
def data(x,a,k):
    w=1+a
    p=k*(1-a)
    e=(x*w).exp()
    E=(e+1/e)/2
    b=(e-1/e)/(2*w)
    v=p+2
    c=E+(p-2)*b
    f=E+v*b
    ca=x*w*b+(p-2)*(x*E-b)/w
    fa=x*w*b+v*(x*E-b)/w
    ct=x*c-b
    ft=x*f-b
    D=v*ct+w*ca
    r=(-4*x).exp()
    # With y=exp(x*k*a), N=-C adj(B)/y and det(B)=r*y*D.
    return (x*k*a).exp()*c,(x*k*a).exp()*f,(r*(v*ft+w*fa),4*w*(-x*k*a).exp(),r*(ca*ft-ct*fa)*(x*k*a).exp(),ca*w-ct*(4-v)),D
def rate(x):
    e=x.exp()
    _,_,N,D=data(x,0*x,(e-1/e)/(e+1/e))
    r=(-4*x).exp()
    p=-(N[0]+N[3])/D
    mu=2/(p+(p*p-4*r).sqrt())
    return mu**2-1

def mult(x,a,k):
    r=(-4*x).exp()
    c,f,N,D=data(x,a,k)
    cp,fp,L,G=data(x,-a,k)
    p=(N[0]*L[0]+N[1]*L[2]+N[2]*L[1]+N[3]*L[3])/(D*G)
    return 2/(p+(p*p-4*r**2).sqrt())

def need(b,*msg):
    if not b: raise ArithmeticError(msg)
def root():
    x=B('1.524478275954649')
    ctx.cap=3
    for _ in range(8):
        z=rate(S([x,1]))
        x=(x-z[1]/(2*z[2])).mid()
    h=B(2)**-250
    lo,hi=x-h,x+h
    need(rate(S([lo,1]))[1]>0 and rate(S([hi,1]))[1]<0)
    p=x+B(0,h)
    z=rate(S([p,1]))
    need(z.prec==3 and z[2]<B('-.39'))
    need(B('1.52447')<p<B('1.52449') and B('.20289')<z[0]<B('.20290'))
    need(abs(z[0]-B('.202895118378028313227956117889631423226642102991373220785019'))<B('1e-60'))
    return p,z[0]
def critical():
    x=B('.95750402407726874')
    for _ in range(8):x=(x-((2*x).tanh()-x)/(1-2*(2*x).tanh()**2)).mid()
    h=B(2)**-250
    need((2*(x-h)).tanh()>x-h and (2*(x+h)).tanh()<x+h)
    need(B(".95750")<x<B(".95751"))
    return x
def row(x,a,k):
    w=1+a
    p=k*(1-a)
    e=(x*w).exp()
    E=(e+1/e)/2
    b=(e-1/e)/(2*w)
    F=(x*k*a).exp()
    r=(-4*x).exp()
    d=(x*E-b)/w
    def side(l):
        t=p+l
        h=E+t*b
        return F*h,F*(x*w*b-k*b+t*d+x*k*h),F*((1-a)*b+x*a*h)
    c,y,j=side(-2)
    f,g,t=side(2)
    return c-r*flip(f),y+r*flip(g),j-r*flip(t)
def flip(p):
    if type(p)==S:return S([(-1)**i*t for i,t in enumerate(p.coeffs())])
    return p.flip()
def even(p):return (p+flip(p))/2
def odd(p):return (p-flip(p))/2
def mid(p):
    return S([c.mid() for c in p.coeffs()])
def shift(p,n):
    return S(p.coeffs()[n:])
def trial(R,L):
    ctx.cap=L+10
    t=S([0,1]);u=t*t
    c=critical()
    g=rate(c+t)
    g[0]=0
    z=R.mid()*u*(2-u)
    x=mid(c+g.reversion()(z))
    a=t*B('1.337865')
    k=S([(c).tanh(),0,B('.12')])
    for it in range(11):
        H,Y,J=row(x,a,k)
        det=even(Y)*even(J)-odd(J)*odd(Y)
        def solve(p):
            return mid(shift(p,2)/shift(det,2))
        a=odd(mid(a+solve(odd(J)*even(H)-even(J)*odd(H))))
        k=even(mid(k+solve(odd(Y)*odd(H)-even(Y)*even(H))))
        k[0]=c.tanh().mid()
    return x,a,k
# Wiener norm in t with u=(lambda*t)^2, so rho=lambda^2.
def norm(p):
    return sum((abs(c) for c in p.coeffs()),B(0)).upper()
def fix(p):return P([x.mid() for x in p.coeffs()])
def lift(p):return p if isinstance(p,T) else T(P([p]))
def shrink(p):
    keep=p.truncate(N)
    return keep,norm(p.right_shift(N))
class T:
    def __init__(self,p,e=0):
        self.p=p
        self.e=B(e).upper()
        self.b=norm(p)
    def bound(self):return (self.b+self.e).upper()
    def ball(self,e):return T(self.p,self.e+e)
    def __add__(self,v):
        v=lift(v)
        return T(self.p+v.p,self.e+v.e)
    __radd__=__add__
    def __neg__(self):return T(-self.p,self.e)
    def __sub__(self,v):return self+(-v)
    def __rsub__(self,v):return v+(-self)
    def __mul__(self,v):
        if not isinstance(v,T):
            return T(self.p*v,self.e*abs(v))
        p,e=shrink(self.p*v.p)
        return T(p,e+self.e*v.bound()+self.b*v.e)
    __rmul__=__mul__
    def __pow__(self,n):
        need(n==2)
        return self*self
    def flip(self):return T(P([(-1)**i*x for i,x in enumerate(self.p.coeffs())]),self.e)
    def exp(self):
        p=self.p
        a=fix(P(S(p).exp().coeffs()))
        r=norm(a.derivative()-p.derivative()*a)+abs(a[0]-p[0].exp())
        h=norm(p.right_shift(1))
        return T(a,r*h.exp()+self.e*self.bound().exp())
    def inv(self):
        a=fix(P(S(self.p).inv().coeffs()))
        v=T(a)
        r=(1-self*v).bound()
        need(r<1,'inv',r,self.b,self.e)
        return v.ball(v.b*r/(1-r))
    def __truediv__(self,v):
        if isinstance(v,T):return self*v.inv()
        return self*(B(1)/v)
    def __rtruediv__(self,v):return self.inv()*v
    def cut(self,m):return T(self.p.right_shift(m),self.e)/(scale**m)
    def div(self):
        # Divide backwards by u-1 at exact zeros, or construct a proposal.
        c=self.p.coeffs()+[B(0),B(0)]
        b=[B(0)]*len(c)
        for i in range(len(c)-3,-1,-1):
            b[i]=(c[i+2]+b[i+2])/(scale**2)
        return T(P(b),self.e/(scale**2-1))
def log1(z):
    p=1+z
    need(z.bound()<1)
    q=fix(P(S(p.p).log().coeffs()))
    r=norm(p.p*q.derivative()-p.p.derivative())+abs(q[0]-p.p[0].log())
    return T(q,(r+z.e)/(1-z.bound()))
def scalar(x,mu):
    E=x.exp()
    c=1-2/(1+E**2)
    g=(E+1/E)/2
    b=(E-1/E)/2
    d=x*g-b
    r=(-4*x).exp()
    p=2+c-mu*(2-c)
    q=-mu-1
    f=x*b+(2+c)*d
    l=d+(2+c)*x*b
    m=1+r*mu
    s=m*f-4*d
    v=m*l-4*x*b
    dc=1-c**2
    dd=x*b
    df=b+x*g+dc*d+(2+c)*dd
    dl=dd+dc*x*b+(2+c)*(b+x*g)
    ds=m*df-4*r*mu*f-4*dd
    dv=m*dl-4*r*mu*l-4*(b+x*g)
    return p*v-q*s,(1+mu)*dc*v+p*dv-q*ds
def zmodel(a):
    return T(P([v.mid()*scale**i for i,v in enumerate(a.coeffs()[:N])]))
def solvez(c,p,z,tx):
    l=log1(z)
    mu=(l/2).exp()
    b=(tx-c-(p-c)*u).cut(2).div()
    x=c+(p-c)*u+u*(u-1)*T(fix(b.p))
    e=B('1e-51')
    f=scalar(x,mu)[0].cut(2).div().div()
    y=scalar(x.ball(e*(u*(u-1)).bound()),mu)[1].div()
    bound=f.bound()*y.inv().bound()
    print('rate',bound.str(4),'free',f.bound().str(4),'inv',y.inv().bound().str(4))
    q=(1-y.inv()*y).bound()
    print('PASS rate contraction',q.str(5))
    need(q<B('.01') and bound<e/2)
    return x.ball(e*(u*(u-1)).bound()),l
def solvec(x,c,ta,tk):
    k0=1-2/(1+(2*c).exp())
    a=ta
    k=k0+u*tk.cut(2)
    e=B('1e-35')
    H=row(x,a,k)[0]
    f,g=even(H).cut(2),odd(H).cut(3)
    a=a.ball(e*scale)
    k=k.ball(e*scale**2)
    _,Y,J=row(x,a,k)
    L,B1,C,D=odd(Y).cut(1),even(J),even(Y).cut(2),odd(J).cut(1)
    I=(L*D-B1*C).inv()
    a1,b1=(I*(B1*g-D*f)).bound(),(I*(C*f-L*g)).bound()
    print('cycle',a1.str(4),b1.str(4),'inv',I.bound().str(4))
    q1=(1-I*D*L+I*B1*C).bound()+(I*D*B1-I*B1*D).bound()
    q2=(I*C*L-I*L*C).bound()+(1+I*C*B1-I*L*D).bound()
    print('PASS cycle contraction',q1.str(5),q2.str(5))
    need(q1<B('.01') and q2<B('.01') and a1<e/2 and b1<e/2)
    need(a.p[1]>a.e+1)
    return a,k
def solvemy(x,a,k,l,y):
    r=(-4*x).exp()
    _,_,N,D=data(x,a,k)
    _,_,L,G=data(x,-a,k)
    F=N[0]*L[0]+N[1]*L[2]+N[2]*L[1]+N[3]*L[3]
    m=(u*y).exp()
    H=(D*G*(1+(r*m)**2)-m*F).cut(2)
    e=B('1e-24')
    m=(u*y.ball(e)).exp()
    V=(2*D*G*r**2*m-F)*m
    inv=V.inv()
    b=(H*inv).bound()
    print('log mult',b.str(4),'inv',inv.bound().str(4))
    q=(1-inv*V).bound()
    print('PASS multiplier contraction',q.str(5))
    need(q<B('.01') and b<e/2)
    return -l.cut(2)/y.ball(e)
def shape(b,error,rho):
    # b stores coefficients in the rescaled t, error is the Wiener allowance.
    vals=[b[2*i]/rho**i for i in range(N//2)]
    co=[v+B(0,error/rho**i) for i,v in enumerate(vals)]
    def weighted(c,m):
        q=B(1)
        s=B(0)
        for j in range(1,m+1):
            s+=q*c[j]
            if j<m:q*=B(2*(m-j))/(2*m-j-1)
        return s
    v=[-k*t for k,t in enumerate(co)]
    d=[-j*(j+1)*(j+2)*co[j+2] for j in range(len(co)-2)]
    vv=[weighted(v,m) for m in range(1,12)]
    need(vv[0]>B('.38') and vv[1]<B('.081'))
    for t in vv[2:]:need(B('.20')<t<B('.34'))
    for n in range(2,10):
        delta=weighted(d,n-1)
        need((-1)**n*delta>0)
        need((delta-(vv[n]-vv[n-1])*(2*n-3)*(2*n-1)).contains(0))
    for n in range(2,11):
        diff=(n+1)*(2*n-3)*vv[n]*vv[n-2]-(n+1)*(2*n-3)*vv[n-1]**2
        # c_n/c_(n-1)=(2n-3)/(2n), c_(n+1)/c_n=(2n-1)/(2n+2)
        diff+=3*vv[n]*vv[n-2]
        need((-1 if n in (3,5) else 1)*diff>0,n)
    need(vv[9]>B('.24'))
    L=136
    for n in range(10,L+2):
        val=weighted(d,n-1)
        need(B('.021')<val<B('.034'),n,val.str(10))
        if n>=12:need(B('.024')<val<B('.026'),n)
    # Compare D_n to its limit, using j=k-2, m=n-1=L+x.
    # j runs from 1 to L. Denominator factors for q_mj.
    def allowance(p):
        from math import factorial
        return error*factorial(p)*(rho/(rho-1))**p
    tail=sum(k**5*abs(vals[k]) for k in range(L+3,len(vals)))+allowance(5)
    need(tail<B('.0001'),tail)
    total=sum(-k*(k-1)*(k-2)*vals[k] for k in range(3,len(vals)))+B(0,allowance(3))
    small=sum(d[1:L+1])
    den=P([1]);num=P([])
    for j in range(L,0,-1):
        if j<L:
            num*=P([2*(L-j),2])
            den*=P([2*L-j-1,2])
        num+=den*d[j]
    # The highest coefficient in num - den * small is identically zero.
    need((num-den*small)[L-1].contains(0))
    r=(num-den*small).truncate(L-1)*P([L+1,1])
    need(len(den)==L and len(r)<=L)
    for j in range(L):need(abs(r[j])<B('.009')*den[j],j,(r[j]/den[j]).str(8))
    need(B('.0245')<total<B('.0246'))
    for n in range(12,L+2):
        need(n*abs(weighted(d,n-1)-total)<B('.011'),n)
    print('PASS first differences alternate 2..9, positive thereafter')
    print('PASS tail',tail.str(5),'limit D',total.str(25))
    print('PASS strict log convexity except at 3 and 5')
    print('PASS optimal endpoints',vv[1].str(24),vv[0].str(24))

def run():
    global N,u,scale
    ctx.prec=1100
    N=880
    scale=B(201)/200
    p,R=root()
    s=critical()
    c=s+B(0,B(2)**-250)
    x,a,k=trial(R,N)
    x,a,k=mid(even(x)),mid(odd(a)),mid(even(k))
    m=mult(x,a,k)
    y=mid(even(shift(m.log(),2)))
    ctx.cap=N
    u=T(P([0,0,scale**2]))
    z=u*(2-u)*R
    for model,par in [(x,0),(a,1),(k,0),(y,0)]:
        need(all(j%2==par or v==0 for j,v in enumerate(model.coeffs()[:N])))
    X,l=solvez(c,p,z,zmodel(x))
    A,K=solvec(X,c,zmodel(a),zmodel(k))
    beta=solvemy(X,A,K,l,zmodel(y))
    rho=scale**2
    b=beta.p
    error=beta.e/(rho-1)
    need(error<B('3.14e-22'))
    V=B(0)
    for j in range(1,N//2):
        V-=j*b[2*j]/(rho**j)
        need(V-error>B('.01799') and V+error<B('.479'),j)
        if j!=4:need(V-error>B('.03'),j)
        else:need(V+error<B('.018'))
        if j in (1,2,3,4,5,N//2-1): print('PASS prefix',j,V.str(19))
    V=V+B(0,error)
    need(abs(V-B('0.247649466963747584'))<B('1e-18'))
    need(abs(V/(2*B.pi().sqrt())-B('.069860624816050289'))<B('1e-18'))
    print('PASS prefix error',error.str(5),'limit',V.str(18))
    print('PASS leading amplitude',(V/(2*B.pi().sqrt())).str(18))
    shape(b,beta.e,rho)
if __name__=='__main__':run()
