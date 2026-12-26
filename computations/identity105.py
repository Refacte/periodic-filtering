"""Independent two-cycle check in Z, directly using the forward maps.
Run python -B identity105.py. See Identity-review105.md, Part III.
"""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled.")
from flint import arb as B,arb_series as S,ctx
import cycle104 as c
N=60
target=c.generate(N)
ctx.prec=2350
ctx.cap=2*N+4
s=S([0,1]);z=s*s
def det(C):return C[0]*C[3]-C[1]*C[2]
def adj(C):return (C[3],-C[1],-C[2],C[0])
def prod(A,B):return tuple(A[2*i]*B[j]+A[2*i+1]*B[j+2] for i in range(2) for j in range(2))
def inv(A):
    d=det(A)
    return tuple(x/d for x in adj(A))
def at(x,w,t):
    r=(-4*x).exp()
    g=(2*x).exp()
    y=(g-1)/(g+1)-t
    p=(x*(t+w)).exp(); m=(x*(t-w)).exp()
    e=(p+m)/2; b=(p-m)/(2*w)
    pw=x*p; mw=-x*m
    bw=(pw-mw)/(2*w)-b/w
    pt=x*p;mt=x*m
    bt=(pt-mt)/(2*w)
    ew=(pw+mw)/2;et=(pt+mt)/2
    C=(y+2,-w,ew+(y-2)*bw,et+(y-2)*bt-b)
    D=(2-y,w,-r*(ew+(y+2)*bw),-r*(et+(y+2)*bt-b))
    return C,D,e+(y-2)*b,-r*(e+(y+2)*b)
def scalar(x,mu):
    C,B,*_=at(x,S([1]),S([]))
    return det([p-mu*q for p,q in zip(C,B)])
# scalar bisection
lo=B(".9575");hi=B(".9576")
for _ in range(1920):
    mid=(lo+hi)/2
    if (2*mid).tanh()>mid:lo=mid
    else:
        assert (2*mid).tanh()<mid;hi=mid
assert lo<hi and (2*lo).tanh()>lo and (2*hi).tanh()<hi
a=S([lo.union(hi)])
jac=scalar(a+z,S([1]))[2]
assert abs(jac)>0
mu=(1+z).sqrt()
for j in range(1,N+2):
    f=scalar(a,mu)
    assert f.prec>=ctx.cap
    a[2*j]=-f[2*j]/jac
resid=scalar(a,mu)
assert resid.prec>=ctx.cap and all(resid[i].contains(0) for i in range(ctx.cap))
chi=1-2/(1+(2*a).exp())
def blocks(w,k):
    D=at(a,1+w,chi-k*(1-w))
    E=at(a,1-w,chi-k*(1+w))
    return D,E,D[2]+E[3]
k0=S([chi[0]])
trials=[]
for first,second in [(1,0),(3,0),(1,2)]:
    f=blocks(s*first,k0+z*second)[2]
    trials.append((f[2],f[3]/first))
p=(trials[1][0]-trials[0][0])/8
r=(trials[1][1]-trials[0][1])/8
q=(trials[2][0]-trials[0][0])/2
v=(trials[2][1]-trials[0][1])/2
assert abs(p*v-q*r)>0
A=inv((p,q,r,v))
def solve(g,h):return -A[0]*g-A[1]*h,-A[2]*g-A[3]*h
W,K=solve(trials[0][0]-p,trials[0][1]-r)
print('J, W, K',*[x.str(19) for x in (p*v-q*r,W,K)])
assert W>0
w=s*W.sqrt(); k=k0+K*z
for j in range(2,N+2):
    f=blocks(w,k)[2]
    assert f.prec>=ctx.cap
    W,K=solve(f[2*j],f[2*j+1]/w[1])
    w[2*j-1]=W/(2*w[1])
    k[2*j]=K
D,E,f=blocks(w,k)
assert f.prec==ctx.cap and all(f[i].contains(0) for i in range(ctx.cap))
# physical transfer
def checkcycle(w,k):
    D,E,f=blocks(w,k)
    F=prod(prod(inv(D[1]),E[0]),prod(inv(E[1]),D[0]))
    tr=F[0]+F[3];delta=det(F)
    assert abs(2-tr[0])>0
    M=S([1])
    for j in range(1,N+2):
        resid=M*M-tr*M+delta
        assert resid.prec>=ctx.cap
        M[2*j]=-resid[2*j]/(2-tr[0])
    return M,tr,delta
M,tr,delta=checkcycle(w,k)
err=delta-(8*a).exp()
assert err.prec>=ctx.cap and all(err[i].contains(0) for i in range(ctx.cap))
err=M*M-tr*M+delta
assert err.prec>=ctx.cap and all(err[i].contains(0) for i in range(ctx.cap))
assert M[2].contains(-2)
def strip(f):
    assert f.prec>=2*N+4 and f[0].contains(0) and f[1].contains(0)
    return S(f.coeffs()[2:],prec=f.prec-2)
beta=-strip((1+z).log())/strip(M.log())
assert beta.prec>=2*N+1 and beta[0].contains(B(1)/2)
def lift(L):
    u=1-(1-z/target["R"]).sqrt()
    return S(L)(u)
for arr,key in [(a,'a'),(w*w,'w2'),(k*(1-w*w),'d'),(M,'M'),(beta,'beta')]:
    T=lift(target[key])
    assert min(T.prec,arr.prec)>=2*N+1
    assert all(arr[2*j].overlaps(T[2*j]) for j in range(N+1))
    print(key,'rad',max(t.rad() for t in arr.coeffs()).str(4))
assert all(((-1)**(j+1)*beta[2*j]).overlaps(c.pullback(target,j)) for j in range(1,N+1))
print('A60',(-beta[120]).str(30))
print('PASS all 305 coefficient comparisons and 60 physical pullbacks')
