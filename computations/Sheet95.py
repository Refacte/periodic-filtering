"""Wiener-algebra certificate for the dominant singularity of the orbit at
the stride threshold. Run with python -B -S. Standard library only.
All floating point / decimal calculations are untrusted proposals."""
from decimal import Decimal as DD,getcontext
from math import factorial, isqrt
from fractions import Fraction as F
from finite93 import I,R,expneg,threshold,pos,need,within,S as S0,read
from pathlib import Path
import json

N=172
S=10**70
def nz(a):
    return sum(map(abs,a))
def rnd(x):
    return (x+S//2)//S
def conv(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):r[i+j]+=x*y
    return r

class W:
    # A coefficient list on the unit disk in units 1/S and total l1 error e/S
    def __init__(o,p,e=0):
        need(all(type(x)==int for x in p) and type(e)==int and e>=0)
        o.p=p;o.e=e
    def norm(o):return nz(o.p)+o.e
    def __add__(x,y):
        if type(y)==int:y=scl(y)
        a=x.p;b=y.p
        return W([u+v for u,v in zip(a,b)]+a[len(b):]+b[len(a):],x.e+y.e)
    __radd__=__add__
    def __neg__(x):return W([-a for a in x.p],x.e)
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return -x+y
    def __mul__(x,y):
        if type(y)==int:return W([a*y for a in x.p],x.e*abs(y))
        p=conv(x.p,y.p)
        e=x.norm()*y.e+x.e*nz(y.p)+nz(p[N+1:])
        q=[rnd(a) for a in p[:N+1]]
        return W(q,(e+S-1)//S+len(q))
    __rmul__=__mul__
    def div(x,n):
        need(type(n)==int and n>0)
        return W([a//n for a in x.p],x.e//n+1+len(x.p))
    def pad(x,d):return W(x.p,x.e+d)

def scl(k):return W([k*S])
def lift(i):
    q=i.l*S//S0
    return W([q],-(-i.h*S//S0)-q)
def proposal(y):return W([int(a*S) for a in y])
def shift(y):
    # Exact power substitution at z, using an independently enclosed interval.
    out=[];e=y.e
    for i,a in enumerate(y.p):
        c=zp[i]*W([a])
        out.append(c.p[0]);e+=c.e
    return W(out,e)
def series(x,k):
    # k=0 exp, 1 cosh(sqrt(x)), 2 sinh(sqrt(x))/sqrt(x), 3 derivative of 2
    need(x.norm()<4*S)
    n=96 if k==0 else 48
    def term(j):
        if k==0:return 1,factorial(j)
        if k==1:return 1,factorial(2*j)
        if k==2:return 1,factorial(2*j+1)
        return j+1,factorial(2*j+3)
    p=scl(0)
    for j in reversed(range(n+1)):
        a,b=term(j)
        p=x*p+scl(a).div(b)
    a,b=term(n+1)
    need(2*4**(n+1)*a*S<b)
    return p.pad(1)

def small(c):
    U,V,X=c;Z=shift(X);u=shift(U);v=shift(V)
    J=1-v*(2-v)+u*(2-u)
    f=[];H=[];B=1-r-X+r*Z
    for i,q in enumerate([U,V]):
        E=Q*series(-L*q,0)
        f.append(E-1+B*q+X)
        h=[scl(0)]*3;h[i]=B-L*E;h[2]=1-q;H.append(h)
    f.append(V*V-U*U-J);H.append([-2*U,2*V,scl(0)])
    return f,H

def pair(c):
    m,l,k,x,y,D=c
    B=1-r-x+r*Z
    f=[];G=[]
    for i,(a,b) in enumerate([(m,scl(1)),(l,k)]):
        T=L*L*b*b*D;E=Q*series(-L*a,0)
        A=E*series(T,1);H=E*series(T,2)
        C=-L*b*H;CD=-(L*b)*(L*b)*(L*b)*E*series(T,3)
        f.extend([A-1+B*a+x-b*y*D,C+B*b+(1-a)*y])
        d=[scl(0)]*6;e=[scl(0)]*6
        d[i]=B-L*A;e[i]=-L*C-y
        if i:
            d[2]=(-L*C-y)*D;e[2]=B-L*A
        d[3]=1-a;d[4]=-b*D;d[5]=(L*L*b*b*H).div(2)-b*y
        e[3]=-b;e[4]=1-a;e[5]=CD
        G.extend([d,e])
    f.extend([l*l-m*m+(k*k-1)*D-J,l*k-m])
    G.append([-2*m,2*l,2*k*D,scl(0),scl(0),k*k-1])
    G.append([scl(-1),k,l,scl(0),scl(0),scl(0)])
    return f,G

def inv(A):
    # Only proposes an inverse, checked via matrix multiplication below.
    k=len(A)
    B=[[F(A[i][j].p[0],S) for j in range(k)]+[int(i==j) for j in range(k)]
       for i in range(k)]
    for i in range(k):
        j=next(j for j in range(i,k) if B[j][i])
        B[j],B[i]=B[i],B[j]
        B[i]=[b/B[i][i] for b in B[i]]
        for j in range(k):
            if i!=j:B[j]=[u-B[j][i]*v for u,v in zip(B[j],B[i])]
    q=[[int(S*x) for x in y[k:]] for y in B]
    Y=[[[q[i][j]] for j in range(k)] for i in range(k)]
    for m in range(1,N+1):
        P=[[rnd(sum(sum(x*y for x,y in zip(A[i][h].p[1:m+1],
                                                reversed(Y[h][j]))) for h in range(k)))
            for j in range(k)] for i in range(k)]
        for i in range(k):
            for j in range(k):
                Y[i][j].append(-rnd(sum(q[i][h]*P[h][j] for h in range(k))))
    return [[W(y) for y in row] for row in Y]

def verify(c,fn):
    f,H=fn(c);k=len(c);tau=S//10**(34 if fn==small else 24)
    need(max(v.norm() for v in c)<S)
    Y=inv(H)
    yn=max(sum(t.norm() for t in row) for row in Y)
    err=max(sum((sum(Y[i][h]*H[h][j] for h in range(k))-int(i==j)).norm()
                for j in range(k)) for i in range(k))
    resid=max(v.norm() for v in f)
    need(yn<30*S and err*10<S and 2*yn*resid<S*tau)
    need(resid*10**(39 if fn==small else 33)<S)
    need(err*10**(38 if fn==small else 29)<S)
    print('PASS',fn.__name__,'approximate inverse below 30, defect and residual verified')
    return [a.pad(tau) for a in c]

def inputData():
    # Threshold identity and branch slopes bound the first 48 coefficients.
    row=json.loads(Path(__file__).with_name('proposals93.json').read_text())[0]
    lam=read(row['lambda']).pad(S0//10**85)
    pos(threshold(I(lam.l)));pos(-threshold(I(lam.h)))
    within(lam,R(1147,1000),R(1148,1000))
    s=expneg(lam/2);r=s*s
    d=R(1)-r
    z=-1/(1+I(isqrt(d.l*S0),isqrt(d.h*S0)+1))
    within(-z,R(54,100),R(55,100))
    u=1/(2+2*s);v=u+R(1,2)
    Q=(1-u+r*u)/expneg(lam*u)
    A=1/(Q*lam*lam)
    C=(2-(1+r)/expneg(lam*r/(1+r)))/(lam*lam)
    within(Q-1,R(12,100),R(13,100))
    within(A,R(66,100),R(68,100))
    pos(C-R(14,100))
    X=[R(0),R(-103,1000)]
    U=[u];V=[v];E=[1-u+r*u];F=[1-v+r*v]
    for n in range(1,48):
        def term(t,e):
            a=t[0]
            h=-lam*sum(i*t[i]*e[n-i] for i in range(1,n))/n
            b=sum(t[i]*(r*z**(n-i)-1)*X[n-i] for i in range(1,n))
            k=1-r-lam*e[0]
            return h,-(h+b)/k,-(1-a+r*a*z**n)/k
        h,u0,u1=term(U,E);g,v0,v1=term(V,F)
        if n>1:
            c=sum(V[i]*V[n-i]-U[i]*U[n-i] for i in range(1,n))
            a=(1-z**n)*(2*(v*v0-u*u0)+c)+2*z**n*(v0-u0)
            b=(1-z**n)*2*(v*v1-u*u1)+2*z**n*(v1-u1)
            X.append(-a/b)
        U.append(u0+u1*X[n]);V.append(v0+v1*X[n])
        E.append(h-lam*E[0]*U[n]);F.append(g-lam*F[0]*V[n])
        pos(-X[n])
    pos(R(1,10)+sum(X[i]*R(455,1000)**i for i in range(1,48)))
    need(51**48*100<100**48)
    print("PASS first 47 terms at .455 exceed -.10, geometric correction below .01")
    init=[[lift(z**i*t) for i,t in enumerate(x)] for x in [U,V,X]]
    return lift(lam),lift(r),lift(Q),[lift(z**i) for i in range(N+1)],init

def proposedData():
    
    getcontext().prec=86
    L=DD('1.147479794811413773671267222328878208852')
    s=(-L/2).exp();r=s*s
    u=1/(2+2*s);v=u+DD('.5')
    
    z=-1/(1+(1-r).sqrt())
    l=DD('.103')
    def baseQ(U):return (1-u+r*u)*(-L*(U-u)).exp()
    J0=v*v-u*u
    u2=DD('-0.12532013340744444543992230331362147487437955')*2-u; v2=(J0+u2*u2).sqrt()
    x2=1-(baseQ(u2)-r*u2)/(1-u2)
    def ser(nmax,first=True):
     a,b,c=(u,v,DD(0)) if first else (u2,v2,x2)
     q=baseQ(a);p=baseQ(b)
     k=1-r-c-L*q;h=1-r-c-L*p
     E=[q];F=[p];U=[a];V=[b];X=[c];J=[J0]
     for n in range(1,nmax+1):
      def init(Q,E,K,H):
       eu=-L*sum(i*Q[i]*E[n-i] for i in range(1,n))/n
       zu=sum(Q[i]*(r*z**(n-i)*(X[n-i] if first else X0[n-i])-X[n-i]) for i in range(1,n))
       if not first:zu+=r*H*z**n*X0[n]
       return eu,-(eu+zu)/K,-(1-H+r*H*z**n*(1 if first else 0))/K
      eu,e0,e1=init(U,E,k,a)
      ev,f0,f1=init(V,F,h,b)
      diff=sum(V[i]*V[n-i]-U[i]*U[n-i] for i in range(1,n))
      res=2*(b*f0-a*e0)+diff
      grad=2*(b*f1-a*e1)
      if first:
       res=(1-z**n)*res+2*z**n*(f0-e0)
       grad=(1-z**n)*grad+2*z**n*(f1-e1)
      else:res-=Jreal[n]
      xx=-l if first and n==1 else -res/grad
      X.append(xx);U.append(e0+e1*xx);V.append(f0+f1*xx)
      E.append(eu-L*q*U[n]);F.append(ev-L*p*V[n])
      J.append(2*(b*V[n]-a*U[n])+diff)
     return U,V,X,J
    nmax=N
    U0,V0,X0,Jreal=ser(nmax);U2,V2,X2,J2=ser(nmax,False)
    def avg(X,Y):return [(x+y)/2 for x,y in zip(X,Y)]
    def diff(X,Y):return [(x-y)/2 for x,y in zip(X,Y)]
    def mul(X,Y):return [sum(X[j]*Y[i-j] for j in range(i+1)) for i in range(nmax+1)]
    def div(X,Y):
     Z=[]
     for i in range(nmax+1):Z.append((X[i]-sum(Y[i-j]*Z[j] for j in range(i)))/Y[0])
     return Z
    W=diff(U0,U2)
    allc=[avg(U0,U2),avg(V0,V2),div(diff(V0,V2),W),avg(X0,X2),div(diff(X0,X2),W),mul(W,W)]
    return [proposal([x*z**i for i,x in enumerate(y)]) for y in [U0,V0,X0]],list(map(proposal,allc))

L,r,Q,zp,init=inputData()
need(L.norm()<2*S and r.norm()<S and Q.norm()<2*S)
C,H=proposedData()
for c,v in zip(C,init):
    c.e+=sum(abs(c.p[i]-t.p[0])+t.e for i,t in enumerate(v))
need(10**8*55**48<100**48)
U,V,Z=verify(C,small)
need(max(U.norm(),V.norm(),Z.norm())<S)
J=1-V*(2-V)+U*(2-U)
m,l,k,x,y,D=verify(H,pair)

def origin(t):return W([t.p[0]],t.e)
def root(A):
    lo=isqrt((A.p[0]-A.e)*S);hi=isqrt((A.p[0]+A.e)*S)+1
    return W([lo],hi-lo)
w0=root(D)
for q,t in zip([m+w0,l+k*w0,x+y*w0],init):
    need((origin(q)-t[0]).norm()*10**17<S)
def evalD(q):
    a=F(0)
    for b in reversed(D.p):a=a*q+b
    return a
lo=F(908351084186289487,10**18);hi=lo+F(1,10**18)
need(evalD(lo)>D.e and evalD(hi)<-D.e)
need(0<lo<hi<F(91,100))
need(19*S//100<D.p[0]-D.e)
def factor():
    # G_i=-sum_{j>i} D_j q^(j-i)
    q=W([int(S*lo)],int((hi-lo)*S)+1)
    g=scl(0);p=[];e=11*D.e
    for a in reversed(D.p[1:]):
        g=q*(g-W([a]))
        p.append(g.p[0]);e+=g.e
    return W(p[::-1],e)
G=factor()
def sqpoly(v):
    p=[isqrt(v.p[0]*S)]
    for i in range(1,31):
        p.append((v.p[i]*S-sum(p[j]*p[i-j] for j in range(1,i)))//(2*p[0]))
    return W(p)
p=sqpoly(G)
need(2*p.p[0]-p.norm()>S//3)
need((p*p-G).norm()*10**8<S)
# sqrt(G) is within 1e-7 of p in l1 by the binomial series.
h=p.pad(S//10**7)*y
need(h.p[0]-h.e>248*S//1000 and h.p[0]+h.e<249*S//1000)
need(h.norm()-h.p[0]<44*S//1000)
need(nz(h.p[13:])+h.e<2*S//10**5)
need(nz(x.p[48:])+x.e<S//10**8)
need(4*48*48*91**47<120*100**47 and 91*49**2<100*48**2)
need(91*2*37<100*(2*37-3))
need(44*10**5+120*2001<48*10**5)
need(x.p[0]+nz(x.p[1:])+x.e < -15*S//100)
need(100*Z.norm()<7*S)
need(2*U.p[0]>U.norm())
print('PASS reaches initial height zero, all subsequent heights interior')
print('PASS local sheets match actual orbit, discriminant root in',
      '(0.908351084186289487, 0.908351084186289488)')
print('PASS main coefficient in (0.248,0.249), l1 variation below 0.044, tail beyond 12 below 0.00002')
print('PASS all Taylor signs and all-order bounds from degree 48')

# Additional bracket for theta at the tie by the two-sheet formula.
def theta_sign(a):
    w=W([a*S//10**18],1)*W([int(S*lo)],int((hi-lo)*S)+1)
    need(w.norm()<S)
    def eval_at(v):
        u=scl(0)
        for t in reversed(v.p):
            u=u*w+W([t])
        return u.pad(v.e)
    value=Q-1+eval_at(x)+eval_at(y)*root(eval_at(D))
    if value.p[0]>value.e:return 1
    if value.p[0]<-value.e:return -1
    return 0
i,j=8932563218503203*100,8932563218503204*100
need(theta_sign(i)==1 and theta_sign(j)==-1)
need(1427*j*j<10**5*(10**18-j)**2)
need(1429*i*i>10**5*(10**18-i)**2)
print('PASS theta between .8932563218503203 and .8932563218503204, first prefix ratio between .01427 and .01429')
