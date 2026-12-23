'''Enclose the critical optimizer coefficients through order five.
Run with python -B -S orbitcoeff89.py in the package directory.
The interval type, outward rounding, and exponential series come from low88.
'''
from low88 import R, span, expneg, pos, lt, inside

def expm(t):
    return expneg(t/4)**4

def root(h):
    r=expm(2*h)
    return h*(1+r)-2*(1-r)

lo,hi=R(19150080481545374813,10**19),R(19150080481545374814,10**19)
lt(root(lo),0)
pos(root(hi))
h=span(lo,hi)
s=expm(h)
r=s*s
lam=2*h
l=1/(2*(1+s))
v=l+R(1,2)
q=(1-expm(lam*l)/(1-l+r*l))/(lam**2)
def slope(t):
    return (1-r)*(1/(lam**2)-q)-expm(lam*t)/lam
lt(slope(l),0)
pos(slope(v))
omega=[2/(-slope(l)),2/slope(v)]
a=sum(w*t*(1-t) for w,t in zip(omega,[l,v]))
b=sum(w*((1-t)**2+r*t*t) for w,t in zip(omega,[l,v]))
c=r*a
pos(a-c)
pos(b-2*c)
W=(1+2*s)/(h-1+s)+s*(2+s)/(1-s-h*s)
k=4*(1-s)*(1-(3+2*h)*r)/((h-1+s)*(1-s-h*s)*(s+1/s)*W)
rho=(1+r)/(1-r)
khat=k*rho

N=5
zero=[R(0)]*(N+1)
x=zero.copy()
x[1]=R(1)
def add(*args):
    return [sum(vals) for vals in zip(*args)]
def scale(u,f):
    return [u*z for z in f]
def mul(f,g):
    return [sum(f[i]*g[d-i] for i in range(d+1)) for d in range(N+1)]
def comp(f,g):
    out=zero
    for w in reversed(f):
        out=mul(out,g)
        out[0]=out[0]+w
    return out

def switch(t,X,Y):
    # Taylor series in displacement w of the stationary switch.
    S=slope(t)
    inv=1/S if S.a>0 else -(1/(-S))
    terms=zero.copy()
    terms[2]=expm(lam*t)/2
    for i in range(3,N+1):
        terms[i]=-lam*terms[i-1]/i
    w=zero.copy()
    for j in range(1,N+1):
        val=add(comp(terms,w),scale(1-t,X),scale(r*t,Y),mul(w,add(scale(r,Y),scale(-1,X))))
        w[j]=-inv*val[j]
    return w

def residual(P):
    PP=comp(P,P)
    out=zero
    for t,sign in [(l,1),(v,-1)]:
        u=switch(t,x,P)
        w=switch(t,P,PP)
        out=add(out,scale(sign,add(scale(2*t,u),mul(u,u),scale(2*(1-t),w),scale(-1,mul(w,w)))))
    return out

P=scale(-1,x)
for j in range(2,N+1):
    denom=b if j%2==0 else b-2*c
    P[j]=-residual(P)[j]/denom

A=P[2]
d=A/2
inverse=x.copy()
for j in range(2,N+1):
    inverse[j]=d*mul(inverse,inverse)[j]
U=comp(P,inverse)
H=add(U,scale(-d,mul(U,U)))
G=2*H[3]
gamma=G/rho
E=H[5]
logcoef=(3*G*G/2+4*E)/(2*G)

def enclose(name,value,lower):
    # lower is in millionths, certify a width of one millionth.
    inside(value,R(lower,10**6),R(lower+1,10**6))
    print("PASS",lower,"< 10^6 *",name,"<",lower+1)

enclose("A",A,-65898654)
enclose("gamma",gamma,472292313)
enclose("k",k,389788)
enclose("Gamma",G,493253606)
enclose("khat",khat,407088)
enclose("E",E,137578508036)
enclose("alpha",logcoef,927781064)
enclose("leading",1/G.sqrt(),45026)
