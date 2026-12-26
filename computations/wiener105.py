"""Integer polynomial verification of Theorem 97. See Wiener-review105.md.
Only proposed polynomial centers use floating point. The bound checks use
exact Python integers, fractions and FLINT integer polynomials.
"""
from flint import fmpz_poly as Poly, arb as B, arb_series as S, ctx
from math import factorial
from fractions import Fraction as F

BITS=410
Q=2**BITS
N=1032
L=133
H=128

def need(p,*msg):
    if not p:raise ArithmeticError(msg)
def up(a,b):
    need(type(a)==type(b)==int and b>0)
    return -((-a)//b)
def mass(p):
    return int(sum(abs(c) for c in p.coeffs()))
def size(x):
    return x.b+x.r
def unit(n):return W(Poly([n]))
def lift(x):
    if isinstance(x,W):return x
    need(type(x)==int)
    return unit(x*Q)

class W:
    # (p + E) / Q, ||E||_1 <= r. No truncation is implicit.
    def __init__(self,p,r=0):
        need(isinstance(p,Poly) and type(r)==int and r>=0 and len(p)<=N)
        self.p=p
        self.r=r
        self.b=mass(p)
    def center(self):return W(self.p)
    def pad(self,r):return W(self.p,self.r+r)
    def __add__(self,z):
        if isinstance(z,J):return NotImplemented
        z=lift(z)
        return W(self.p+z.p,self.r+z.r)
    __radd__=__add__
    def __neg__(self):return W(-self.p,self.r)
    def __sub__(self,z):return self+(-z)
    def __rsub__(self,z):return (-self)+z
    def __mul__(self,z):
        if isinstance(z,J):return NotImplemented
        if type(z)==int:return W(self.p*z,self.r*abs(z))
        z=lift(z)
        P=self.p*z.p
        keep=P.truncate(N)
        r=size(self)*z.r+self.r*z.b+mass(P.right_shift(N))
        return W(keep//Q,up(r,Q)+len(keep))
    __rmul__=__mul__
    def div(self,n):
        need(type(n)==int and n>0)
        return W(self.p//n,up(self.r,n)+len(self.p))
    def inv(self):
        # Formal reciprocal is only a guess. Check residual in W.
        guess=S([B(int(v))/Q for v in self.p.coeffs()]).inv()
        a=integer_model(guess,False)
        err=size(1-self*a)
        need(err<Q,'inverse')
        return a.pad(up(a.b*err,Q-err))
    def exp(self):
        # Taylor degree 32 on a radius 1/2048, then square.
        k=0
        while size(self)*2048>Q*(1<<k): k+=1
        y=self.div(1<<k)
        z=lift(1)
        for j in range(32,0,-1):
            z=1+(z*y).div(j)
        z=z.pad(up(2*Q,factorial(33)*2048**33))
        for _ in range(k):z=z*z
        return z
    def cut(self,m):
        # Exact division by s**m only at known zeros, otherwise projection.
        p=self.p.right_shift(m)
        return (W(p,self.r)*(H**m)).div(L**m)
    def parity(self,n):
        return W(Poly([a if j%2==n else 0 for j,a in enumerate(self.p.coeffs())]),self.r)
    def divide_fold(self):
        a=[int(x) for x in self.p.coeffs()]+[0,0]
        b=[0]*len(a)
        for i in range(len(a)-3,-1,-1):
            b[i]=((a[i+2]+b[i+2])*H*H)//(L*L)
        # Each backward subtraction has < 1 extra scaled unit of error.
        return W(Poly(b),up(self.r*H*H+len(a)*L*L,L*L-H*H))
    def coeff(self,j):return int(self.p[j])
    def near(self,a,b):
        r=F(a); d=r.denominator
        return (abs(self.coeff(0)*d-Q*r.numerator)+self.r*d)*b<d*Q

class J:
    # First derivative, with optional nesting.
    def __init__(self,x,d):
        self.x=x
        self.d=d
    def __neg__(self):return J(-self.x,-self.d)
    def __add__(self,z):
        if type(z)!=J:return J(self.x+z,self.d)
        return J(self.x+z.x,self.d+z.d)
    __radd__=__add__
    def __sub__(self,z):return self+(-z)
    def __rsub__(self,z):return (-self)+z
    def __mul__(self,z):
        if type(z)!=J:return J(self.x*z,self.d*z)
        return J(self.x*z.x,self.x*z.d+self.d*z.x)
    __rmul__=__mul__
    def exp(self):
        z=self.x.exp()
        return J(z,self.d*z)
    def inv(self):
        z=self.x.inv()
        return J(z,-self.d*z*z)
    def div(self,n):return J(self.x.div(n),self.d.div(n))
    def cut(self,m):return J(self.x.cut(m),self.d.cut(m))
    def parity(self,n):return J(self.x.parity(n),self.d.parity(n))
    def divide_fold(self):return J(self.x.divide_fold(),self.d.divide_fold())

def integer_model(series,scale):
    p=[]
    for i,c in enumerate(series.coeffs()[:N]):
        a=c.mid()*Q
        if scale:a*=(B(L)/H)**i
        p.append(int(a.mid().floor().fmpz()))
    return W(Poly(p))
def mat(X,Y):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Y)] for row in X]
def adj(A):
    (a,b),(c,d)=A
    return [[d,-b],[-c,a]]
def det(A):
    (a,b),(c,d)=A
    return a*d-b*c
def jac(f,pts):
    cols=[]
    for i in range(len(pts)):
        z=f(*(J(p,lift(int(i==j))) for j,p in enumerate(pts)))
        cols.append([c.d for c in z])
    return [list(row) for row in zip(*cols)]
def inv(A):
    if len(A)==1:return [[A[0][0].inv()]]
    a=det(A).inv()
    return [[a*x for x in row] for row in adj(A)]
def test(name,f,trial,r):
    # Fix one integer polynomial preconditioner. Eval residual at center,
    # full Jacobian on the ball. Verify inverse and contraction independently.
    trial=[x.center() for x in trial]
    box=[x.pad(r) for x in trial]
    M=[[x.center().parity(0) for x in row] for row in inv(jac(f,trial))]
    need(all(not f.p.coeffs()[1::2] or all(int(v)==0 for v in f.p.coeffs()[1::2]) for f in trial+sum(M,[])))
    if name in ('critical','stationary','stationary neighborhood'):need(all(len(f.p)<=1 for f in trial+sum(M,[])))
    inv(M)
    b=mat(M,[[v] for v in f(*trial)])
    K=mat(M,jac(f,box))
    rate=max(sum(size(int(i==j)-q) for j,q in enumerate(row)) for i,row in enumerate(K))
    free=max(size(v[0]) for v in b)
    print(name,'residual/radius and contraction, upper bounds in trillionths',up(free*10**12,r),up(rate*10**12,Q),flush=True)
    need(2*free<r and 100*rate<Q,name)
    return box
def tanh(x):
    e=(2*x).exp()
    return (e-1)*(e+1).inv()
def F0(x,m):
    # Original two-by-two determinant at unit width, zero center.
    c=tanh(x)
    e=x.exp()
    em=(-x).exp()
    b=(e-em).div(2)
    g=(e+em).div(2)
    d=x*g-b
    r=(-4*x).exp()
    ha=x*b+(c-2)*d
    ht=x*(g+(c-2)*b)-b
    fa=x*b+(c+2)*d
    ft=x*(g+(c+2)*b)-b
    return det([[2+c-m*(2-c),-1-m],[ha+r*m*fa,ht+r*m*ft]])
def fold(x,m):
    return F0(x,m),F0(J(x,lift(1)),J(m,lift(0))).d
def endpoints():
    c,=test('critical',lambda x:[tanh(2*x)-x],
            [unit(2531855001027841630727713192442850915555128026826072114226400040249254513354792563628312577265285351651760012977292882746543)],Q>>265)
    p,m=test('stationary',fold,
            [unit(4031061854443553573997575015566292120179928392477058783642501295245655921243820258192821269032827446380242491736848599047285),
             unit(2900094191258554741399037692160834920393369604156690480667110968824997351402982442586261309611487747559199496606026836213760)],Q>>265)
    # Uniqueness on an outer box containing the real turning point of 104.
    test('stationary neighborhood',fold,[p,m],Q//10**8)
    need(c.near('.957504',10**6) and p.near('1.524478',10**6) and m.near('1.096766',10**6))
    R=m*m-1
    need(R.near('.202895118378028313227956117889631423226642102991373220785019',10**60))
    z=jac(fold,[p,m])
    slope=-2*m*z[1][0]*z[0][1].inv()
    need(100*(slope.coeff(0)+slope.r)<-78*Q)
    need(size((-4*p).exp()*m*m)<Q)
    print('PASS critical values and strict negative curvature')
    return c,p,m,R

def raw(x,a,t):
    w=1+a
    e=(x*(t+w)).exp()
    g=(x*(t-w)).exp()
    b=(e-g).div(2)*w.inv()
    r=(-4*x).exp()
    c=tanh(x)
    h=(e+g).div(2)+(c-t)*b
    return (2+c)*a-w*t,h-2*b,(2-c)*a+w*t,-r*(h+2*b)
def blocks(x,a,t):
    b=jac(lambda w,v:raw(x,w,v),[a,t])
    return b[:2],b[2:]
def maincycle(x,c,u,s,A,K):
    a=s*A
    k=tanh(c)+u*K
    q=tanh(x)-k
    return [(a,q+k*a),(-a,q-k*a)]
def cycle(x,c,u,s,A,K):
    v,w=maincycle(x,c,u,s,A,K)
    res=raw(x,*v)[1]+raw(x,*w)[3]
    return res.parity(0).cut(2),res.parity(1).cut(3)
def multipliers(x,c,u,s,A,K):
    v,w=maincycle(x,c,u,s,A,K)
    P,Q=blocks(x,*v)
    G,H=blocks(x,*w)
    M=mat(mat(adj(Q),G),mat(adj(H),P))
    return det(P)*det(G),M[0][0]+M[1][1],det(Q)*det(H)
def run():
    ctx.prec=800
    ctx.cap=N
    c,p,m,R=endpoints()
    import signs104 as old
    ctx.prec=1200
    z=B(R.coeff(0))/Q
    x,a,k=old.trial(z,N)
    y=old.shift(old.mult(x,a,k).log(),2)
    h=old.shift((1+z*S([0,0,2,0,-1])).log(),2)
    ctx.cap=N
    x=integer_model(x,True).parity(0)
    a=integer_model(a,True).parity(1)
    k=integer_model(k,True).parity(0)
    y=integer_model(y,True).parity(0)
    h=integer_model(h,True).parity(0)
    s=W(Poly([0,L*Q//H]))
    u=(s*s).center()
    Z=R*u*(2-u)
    g,=test('log1',lambda g:[((u*g).exp()-1-Z).cut(2)],[h],Q//10**59)
    mu=(u*g.div(2)).exp()
    def alpha(b):
        return c+(p-c)*u+u*(u-1)*b
    b0=(x-c-u*(p-c)).cut(2).divide_fold()
    b,=test('rate',lambda b:[F0(alpha(b),mu).cut(2).divide_fold().divide_fold()],[b0],Q//10**46)
    x=alpha(b)
    A,K=test('cycle',lambda A,K:cycle(x,c,u,s,A,K),[a.cut(1),k.cut(2)],Q//10**33)
    need(A.coeff(0)>Q+A.r)
    p0,p1,p2=multipliers(x,c,u,s,A,K)
    def char(Y):
        v=(u*Y).exp()
        return [(p0-p1*v+p2*v*v).cut(2)]
    Y,=test('logM',char,[y],Q//10**22)
    beta=-g*Y.inv()
    need(all(int(z)==0 for z in beta.p.coeffs()[1::2]))
    need(1000*size(beta)<2201*Q)
    print('PASS weighted norm below 2.201 at eta=17689/16384')
    err=F(beta.r*H*H,Q*(L*L-H*H))
    val=F(0)
    for i in range(1,N//2):
        val-=F(i*beta.coeff(2*i),Q)*F(H,L)**(2*i)
        need(val-err>F('.01799') and val+err<F('.479'),i)
        if i!=4:need(val-err>F('.03'))
        else:need(val+err<F('.018'))
    print('PASS all',N//2-1,'finite prefixes and infinite continuation')
    need(err<F('5.85e-21'))
    need(abs(val-F('.247649466963747584'))+err<F('1e-18'))
    print('PASS S within 1e-18, prefix error bound in units of 1e-24',up(err.numerator*10**24,err.denominator))
if __name__=='__main__':run()
