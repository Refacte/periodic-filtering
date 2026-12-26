"""Exact parameter interval test for the two-sheet system. Run python -B -S recheck96.py.
No decimal proposals used as evidence without subsequent integer verification.
All arithmetic in the proof after the proposals uses integer coefficients with
outward error in the absolute coefficient norm. See Sheet-review96.md."""
from math import factorial, isqrt
from fractions import Fraction as F
from decimal import localcontext, Inexact, Decimal as DD, getcontext
import contextlib, io
with contextlib.redirect_stdout(io.StringIO()):
    import Sheet95 as paper

def need(g,*args):
    if not g: raise ArithmeticError(args)
S=10**32
N=78
M=10
# integer convolution packing, bivariate arrays indexed by i*stride+j
step=2*M+1
unit=80
half=5*10**(unit-1)
def pack(v):
    return DD(''.join(str(i+half).zfill(unit) for i in reversed(v)))-DD(('5'+'0'*(unit-1))*len(v))
def conv(v,w):
    n=len(v)+len(w)-1
    need(sum(map(abs,v))*sum(map(abs,w)) < half)
    if n<42:
        h=[0]*n
        for j,y in enumerate(w):
            if y:
                for i,x in enumerate(v):h[i+j]+=x*y
        return h
    with localcontext() as ctx:
        ctx.prec=(n+3)*unit
        ctx.traps[Inexact]=True
        product=pack(v)*pack(w)+DD(('5'+'0'*(unit-1))*n)
        t=format(product,'f').zfill(n*unit)
    need(len(t)==unit*n)
    return [int(t[j:j+unit])-half for j in range(0,len(t),unit)][::-1]
def cir(a,b):return -(-a//b)
class W:
 def __init__(o,c,e=0):
    need(type(e)==int and e>=0 and all(type(i)==int for i in c))
    while len(c)>1 and c[-1]==0:c.pop()
    o.c=c;o.e=e
    o.n=sum(map(abs,c))
 def norm(o):return o.n+o.e
 def pad(o,k):return W(o.c[:],o.e+k)
 def __neg__(o):return W([-x for x in o.c],o.e)
 def __add__(u,v):
    if type(v)==int:v=r(v)
    a=u.c;b=v.c
    return W([x+y for x,y in zip(a,b)]+a[len(b):]+b[len(a):],u.e+v.e)
 __radd__=__add__
 def __sub__(u,v):return u+(-v)
 def __rsub__(u,v):return -u+v
 def __mul__(u,v):
    if type(v)==int:return W([x*v for x in u.c],u.e*abs(v))
    d=conv(u.c,v.c);e=u.norm()*v.e+v.n*u.e
    k=(N+1)*step;e+=sum(map(abs,d[k:]));d=d[:k]
    a=[]
    for i,x in enumerate(d):
        y=(x+S//2)//S if i%step<=M else 0
        e+=abs(x-S*y);a.append(y)
    return W(a,cir(e,S))
 __rmul__=__mul__
 def div(u,d):
    need(d>0 and type(d)==int)
    q=[(x+d//2)//d for x in u.c]
    return W(q,cir(u.e+sum(abs(a-b*d) for a,b in zip(u.c,q)),d))
 def row(u,k):
    return W(u.c[k*step:k*step+M+1] or [0],u.e)
 def at(u,k):return W([0]*(k*step)+u.c,u.e)
 def tail(u,k):return sum(map(abs,u.c[k*step:]))+u.e
 def power(u,n):
    if not n:return r(1)
    if n==1:return u
    q=u.power(n//2)
    return q*q if n%2==0 else q*q*u
 def inv(u):
    need(len(u.c)<=M+1 and 2*abs(u.c[0])>u.norm())
    c=u.c[0]
    q=[S*S//c]
    for j in range(1,M+1):
        q.append(-sum(x*y for x,y in zip(u.c[1:],reversed(q)))//c)
    v=W(q); a=(1-u*v).norm()
    return v.pad(cir(a*S,2*abs(c)-u.norm()))
 def sqrt(u):
    need(len(u.c)<=M+1 and u.c[0]>0)
    v=[isqrt(u.c[0]*S)]
    for j in range(1,M+1):
        v.append(((u.c[j]*S if j<len(u.c) else 0)-sum(v[i]*v[j-i] for i in range(1,j)))//(2*v[0]))
    return rootbound(u,W(v))
def rootbound(u,v):
    d=2*v.c[0]-v.norm()
    e=(u-v*v).norm()
    need(d>0 and d*d>S*e)
    return v.pad(cir(e*S*d,d*d-e*S))
def r(a,b=1):return W([a*S]).div(b)
def pos(u):
    need(2*u.c[0]>u.norm(),u.c[0],u.norm())
def series(u,k=0):
    need(u.norm()<4*S)
    n=58 if k==0 else 29
    def term(j):
        if k==0:return r(1,factorial(j))
        if k==1:return r(1,factorial(2*j))
        if k==2:return r(1,factorial(2*j+1))
        return r(j+1,factorial(2*j+3))
    need(2*4**(n+1)*S<factorial(n+1 if k==0 else 2*(n+1)))
    p=term(n)
    for j in reversed(range(n)):p=p*u+term(j)
    return p.pad(1)
# The following decimal function and inverse proposals are not trusted.
getcontext().prec=84
def propose(L):
 s=(-L/2).exp();r=s*s;u=1/(2+2*s);v=u+DD('.5')
 a=b=0
 for t,o in ((u,-1),(v,1)):
  w=2*o/((1-r)-L*(1-t+r*t))
  a+=w*t*(1-t);b+=w*((1-t)**2+r*t*t)
 z=-2*a/(b+(b*b-4*r*a*a).sqrt())
 def base(T):return (1-u+r*u)*(-L*(T-u)).exp()
 def other(U):
    V=(v*v-u*u+U*U).sqrt()
    x=1-(base(U)-r*U)/(1-U)
    return V,x,base(V)-1+(1-r-x)*V+x
 U2=DD('-.57')
 gap=DD('1e-32')
 for i in range(10):
    f=other(U2)[2];U2-=f*gap/(other(U2+gap)[2]-f)
 V2,X2,_=other(U2)
 def mul(X,Y):return [sum(X[j]*Y[i-j] for j in range(i+1)) for i in range(N+1)]
 def div(X,Y):
    Z=[]
    for i in range(N+1):Z.append((X[i]-sum(Y[j]*Z[i-j] for j in range(1,i+1)))/Y[0])
    return Z
 def ser(T,R,C,first):
    U=[T];V=[R];X=[C];E=[base(T)];F=[base(R)];Js=[R*R-T*T]
    for n in range(1,N+1):
        def sw(t,e):
            a=t[0]
            h=-L*sum(i*t[i]*e[n-i] for i in range(1,n))/n
            g=sum(t[i]*(r*z**(n-i)*(X[n-i] if first else X0[n-i])-X[n-i]) for i in range(1,n))
            if not first:g+=r*a*z**n*X0[n]
            k=1-r-C-L*e[0]
            return h,-(h+g)/k,-(1-a+(r*a*z**n if first else 0))/k
        g,a,b=sw(U,E);h,c,d=sw(V,F)
        e=sum(V[i]*V[n-i]-U[i]*U[n-i] for i in range(1,n))
        j0=2*(R*c-T*a)+e;j1=2*(R*d-T*b)
        if first:
            X.append(-DD('.103') if n==1 else -((1-z**n)*j0+2*z**n*(c-a))/((1-z**n)*j1+2*z**n*(d-b)))
        else:X.append((J0[n]-j0)/j1)
        U.append(a+b*X[n]);V.append(c+d*X[n])
        E.append(g-L*E[0]*U[n]);F.append(h-L*F[0]*V[n])
        Js.append(j0+j1*X[n])
    return U,V,X,Js
 U0,V0,X0,J0=ser(u,v,DD(0),True)
 U,V,X,_=ser(U2,V2,X2,False)
 avg=lambda a,b:[(x+y)/2 for x,y in zip(a,b)]
 dif=lambda a,b:[(x-y)/2 for x,y in zip(a,b)]
 W0=dif(U0,U);D=mul(W0,W0)
 rho=DD('.908')
 for _ in range(10):
    rho-=sum(x*rho**i for i,x in enumerate(D))/sum(i*x*rho**(i-1) for i,x in enumerate(D))
 return [[x*z**i for i,x in enumerate(v)] for v in [U0,V0,X0]]+[avg(U0,U),avg(V0,V),div(dif(V0,V),W0),avg(X0,X),div(dif(X0,X),W0),D,[rho]]
def centers():
 points=[DD(2*j-M)/M for j in range(M+1)]
 values=[propose(DD(mid)/base+DD(wid)/base*t) for t in points]
 def weights(j):
    p=[DD(1)]
    for i,a in enumerate(points):
        if i!=j:p=[(u-a*v)/(points[j]-a) for u,v in zip([0]+p,p+[0])]
    return p
 w=[weights(j) for j in range(M+1)]
 def model(arr):
    c=[]
    for g in zip(*arr):
        c.extend([int(S*sum(g[j]*w[j][i] for j in range(M+1))) for i in range(M+1)])
        c.extend([0]*M)
    return W(c)
 return [model(arr) for arr in zip(*values)]
def yproposal(H):
    P=[[paper.W([a*(paper.S//S) for a in t.c[::step]]) for t in row] for row in H]
    def convert(h):
        c=[]
        for x in h.p[:N+1]:
            c.append(x*S//paper.S);c.extend([0]*(step-1))
        return W(c)
    return [[convert(y) for y in row] for row in paper.inv(P)]

mid,wid,base=11475,100,10000
a=centers()
# The three scalar parameter functions in the proof.
L=r(mid,base)+W([0,S])*r(wid,base)
s=series(-L.div(2));R=s*s
u=(2+2*s).inv();v=u+r(1,2)
A=B=0
for t,j in ((u,-1),(v,1)):
    q=2*j*(1-R-L*(1-t+R*t)).inv()
    A+=q*t*(1-t);B+=q*((1-t).power(2)+R*t*t)
z=-2*A*(B+(B*B-4*R*A*A).sqrt()).inv()
Q=(1-u+R*u)*series(L*u)
K=(Q*L*L).inv()
C=(2-(1+R)*series(L*R*(1+R).inv()))*(L*L).inv()
pos(Q-1-r(12,100));pos(1+r(132,1000)-Q);pos(K-r(65,100));pos(r(69,100)-K);pos(C-r(14,100))
need(L.norm()<2*S and R.norm()<S and Q.norm()<2*S and z.norm()*100<55*S)
pos(-z-r(54,100))
zp=[r(1)]
for j in range(N):zp.append(zp[-1]*z)
X=[r(0),r(-103,1000)]
U=[u];V=[v];E=[1-u+R*u];F=[1-v+R*v]
for n in range(1,12):
    def sw(t,e):
        a=t[0]
        h=(-L*sum(i*t[i]*e[n-i] for i in range(1,n))).div(n)
        g=sum(t[i]*(R*zp[n-i]-1)*X[n-i] for i in range(1,n))
        k=(1-R-L*e[0]).inv()
        return h,-(h+g)*k,-(1-a+R*a*zp[n])*k
    g,t,b=sw(U,E);h,c,d=sw(V,F)
    e=sum(V[i]*V[n-i]-U[i]*U[n-i] for i in range(1,n))
    j0=2*(v*c-u*t)+e;j1=2*(v*d-u*b)
    if n>1:X.append(-((1-zp[n])*j0+2*zp[n]*(c-t))*((1-zp[n])*j1+2*zp[n]*(d-b)).inv())
    U.append(t+b*X[n]);V.append(c+d*X[n])
    E.append(g-L*E[0]*U[n]);F.append(h-L*F[0]*V[n])
    pos(-X[n])
for q,jets in zip(a,[U,V,X]):
    q.e+=sum((q.row(i)-w*zp[i]).norm() for i,w in enumerate(jets))
def shift(q):return sum((W(q.c[i*step:i*step+M+1] or [0])*zp[i]).at(i) for i in range(N+1)).pad(q.e)
def solve(f,H,u,first):
    k=len(u);Y=yproposal(H)
    yn=max(sum(v.norm() for v in row) for row in Y)
    err=max(sum((sum(Y[i][h]*H[h][j] for h in range(k))-int(i==j)).norm()
                for j in range(k)) for i in range(k))
    res=max(y.norm() for y in f)
    need(max(t.norm() for t in u)<S and yn<30*S)
    need(err*(20 if first else 6)<S)
    need(res*(10**15 if first else 10**13)<S)
    radius=cir(2*yn*res,S)
    need(radius*(10**12 if first else 10**11)<=S)
    need(30*8*55**12*5<100**12)
    print('PASS',('shifted' if first else 'two-sheet'),'radius and inverse defect')
    return [t.pad(radius) for t in u]
us,vs,xs=a[:3]
z1=shift(xs);p=shift(us);q=shift(vs)
f=[];H=[]
for i,t in enumerate([us,vs]):
    y=Q*series(-L*t)
    f.append(y-1+(1-R-xs+R*z1)*t+xs)
    h=[r(0)]*3;h[i]=1-R-xs+R*z1-L*y;h[2]=1-t;H.append(h)
f.append(vs*vs-us*us-(1-q)*(1-q)-p*(2-p));H.append([-2*us,2*vs,r(0)])
us,vs,xs=solve(f,H,a[:3],True)
need(2*us.c[0]>us.norm() and max(us.norm(),vs.norm())<S and xs.norm()*100<7*S)
J=(1-vs)*(1-vs)+us*(2-us)
m,l,k,x,y,D=a[3:9];B=1-R-x+R*xs;f=[];H=[]
for i,(p,q) in enumerate([(m,r(1)),(l,k)]):
    T=L*L*q*q*D;E=Q*series(-L*p)
    A=E*series(T,1);F=E*series(T,2)
    W1=-L*q*F;WD=-(L*q)*(L*q)*(L*q)*E*series(T,3)
    f.extend([A-1+B*p+x-q*y*D,W1+B*q+(1-p)*y])
    d=[r(0)]*6;e=[r(0)]*6
    d[i]=B-L*A;e[i]=-L*W1-y
    if i:
        d[2]=(-L*W1-y)*D;e[2]=B-L*A
    d[3]=1-p;d[4]=-q*D;d[5]=(L*L*q*q*F).div(2)-q*y
    e[3]=-q;e[4]=1-p;e[5]=WD
    H.extend([d,e])
f.extend([l*l-m*m+(k*k-1)*D-J,l*k-m])
H.append([-2*m,2*l,2*k*D,r(0),r(0),k*k-1])
H.append([r(-1),k,l,r(0),r(0),r(0)])
m,l,k,x,y,D=solve(f,H,a[3:9],False)
need(x.norm()+2*x.c[0]<-S*15//100)
def evaluate(u,q):
    need(q.norm()<S)
    v=r(0)
    for i in range(N,-1,-1):
        v=v*q+W(u.c[i*step:i*step+M+1] or [0])
    return v.pad(u.e)
rho=a[-1]
eps=r(1,10**6)
for sign in [-1,1]:pos(-sign*evaluate(D,rho+sign*eps))
rho=rho.pad(eps.norm()); pos(rho-r(88,100));pos(r(93,100)-rho)
g=r(0);G=r(0)
for j in range(N,0,-1):
    g=rho*(g-W(D.c[j*step:j*step+M+1] or [0]))
    G=G+g.at(j-1)
G=G.pad(14*D.e)
need(14*(100-93)>93)
p=[G.row(0).sqrt()]
d=(p[0]*2).inv()
for i in range(1,25):
    t=(W(G.c[i*step:i*step+M+1] or [0])-sum(p[j]*p[i-j] for j in range(1,i)))*d
    p.append(W(t.c))
p=sum(W(t.c).at(i) for i,t in enumerate(p))
h=rootbound(G,p)*y
need(h.c[0]*100>24*S and (h.norm()-h.c[0])*100<5*S)
need(10**5*h.tail(13)<2*S and 10**8*x.tail(48)<S)
need(4*48**2*93**47<320*100**47 and 93*49**2<100*48**2)
need(93*2*37<100*(2*37-3))
need(19*10**6-320*2001>18*10**6)
w0=D.row(0).sqrt()
for f,t in zip([m.row(0)+w0,l.row(0)+k.row(0)*w0,x.row(0)+y.row(0)*w0],[u,v,r(0)]):
    need((f-t).norm()*10**11<S)
print('PASS branch selection, unique square root, coefficient bounds for n >= 48')
b=[r(1)]
for j in range(1,48):b.append(b[-1].div(2) if j==1 else (b[-1]*(2*j-3)).div(2*j))
q=[rho.power(i) for i in range(48)]
X=[r(0)]
for n in range(1,48):
    v=q[n]*(x.row(n)+h.row(n))-sum(b[n-j]*q[j]*h.row(j) for j in range(n))
    X.append(v)
    pos(-v)
print('PASS initial 47 signs')
for num,sign in [(86,1),(93,-1)]:
    t=rho*r(num,100)
    pos(sign*(Q-1+evaluate(x,t)+evaluate(y,t)*evaluate(D,t).sqrt()))
print('PASS initial height fraction between .86 and .93 for 1.1375 <= lambda <= 1.1575')
