"""Exact finite certificate on a continuum of rates. Run python -B -S band88.py.
Binary floating point proposes boxes and probes only. Every accepted inequality
uses a directed integer enclosure on a common grid. An inconclusive check forces subdivision or stops the certificate.
"""
from math import exp, expm1, sqrt

Q = 1 << 72
def check(cond):
    if not cond:
        raise ArithmeticError('failed enclosure')

class I:
    __slots__=('l','u')
    def __init__(self,l,u=None):
        self.l,self.u=l,(l if u is None else u)
        check(type(self.l) is int and type(self.u) is int and self.l<=self.u)
    def __neg__(self):return I(-self.u,-self.l)
    def __add__(self,b):
        if type(b) is int:return I(self.l+b*Q,self.u+b*Q)
        return I(self.l+b.l,self.u+b.u)
    __radd__=__add__
    def __sub__(self,b):return self+(-b)
    def __rsub__(self,b):return (-self)+b
    def __mul__(self,b):
        if type(b) is int:return I(self.l*b,self.u*b) if b>=0 else I(self.u*b,self.l*b)
        p,q,r,t=self.l*b.l,self.l*b.u,self.u*b.l,self.u*b.u
        return I(min(p,q,r,t)//Q,-(-max(p,q,r,t)//Q))
    __rmul__=__mul__
    def __truediv__(self,b):
        if type(b) is int:
            check(b>0)
            return I(self.l//b,-(-self.u//b))
        check(b.l>0)
        return self*I(Q*Q//b.u,-(-Q*Q//b.l))
    def __rtruediv__(self,b):return I(b*Q)/self
    def mid(self):return (self.l+self.u)/(2*Q)
    def radius(self):return max(abs(self.l),abs(self.u))
    def __repr__(self):return str((self.l/Q,self.u/Q))
def pt(x):return I(round(x*Q))
def sym(x):return I(-x.radius(),x.radius())
def negexp(x):
    # exp(-x), Taylor enclosure on [0,1/2] followed by three squarings
    check(0<=x.l<=x.u<=4*Q)
    u=x/8
    y=I(0,Q)
    for j in range(24,0,-1):y=1-u*y/j
    for _ in range(3):y=y*y
    return y
def tail(x):
    # (exp(-x)-1+x)/x^2. Monotone by integral representation.
    # For |x|<=2, the residual factor after degree n lies in [0,2]
    # by absolute summation from denominator n+3 onward.
    check(x.radius()<=2*Q)
    n=3 if x.radius()*32<Q else 6 if x.radius()*3<Q else 12
    y=I(0,2*Q)
    for j in range(n+2,2,-1):y=1-x*y/j
    return y/2
def params(a):
    s=negexp(a/2)
    r=s*s
    l=1/(2*(1+s))
    w=negexp(a*l)
    q=(1-4*w*l)/(a*a)
    A=2*w*(a/2-1+s)/(a*a)
    B=2*w*(1-s-a*s/2)/(a*a)
    return s,r,l,w,q,A,B

# Untrusted floating-point proposal.
def trial(a,mu,J,eps):
    r=exp(-a)
    l=1/(2*(1+sqrt(r)))
    q=(1-4*l*exp(-a*l))/(a*a)
    def row(x,y,first):
        out=[]
        for j,v in enumerate((l,l+.5)):
            if first and not j:out.append((0.,0.));continue
            t=v
            for _ in range(10):
                dt=(expm1(-a*t)+(1-r)*t+a*a*((1-t)*x+r*t*y))/((1-r)-a*exp(-a*t)+a*a*(r*y-x))
                t-=dt
                if abs(dt)<2e-15:break
            out.append((t,2*a*a/abs((1-r)-a*exp(-a*t)+a*a*(r*y-x))))
        return out
    X=[0.]+[q]*(J+1)
    for _ in range(12):
        X[J+1]=q-mu*(X[J]-q)
        R=[row(X[j],X[j+1],j==0) for j in range(J+1)]
        upper=[0.];right=[0.]
        for j in range(1,J+1):
            (t,_),(v,_)=R[j-1]
            (u,_),(w,_)=R[j]
            g=1-(v-t)*(v+t)-(w-u)*(2-w-u)-eps*(X[j]-q)
            b=sum(p*r*z*z for z,p in R[j-1])+sum(p*(1-z)**2 for z,p in R[j])-eps
            c=sum(p*r*z*(1-z) for z,p in R[j])
            k=sum(p*z*(1-z) for z,p in R[j-1])
            if j==J:b-=c*mu
            b-=k*upper[-1]
            upper.append(c/b)
            right.append((-g-k*right[-1])/b)
        for j in range(J,1,-1):right[j-1]-=upper[j-1]*right[j]
        if max(map(abs,right))<5e-15:break
        for j in range(1,J+1):X[j]+=right[j]
    return q,X,R
def choose(a,n):
    h=a/2;s=exp(-h)
    W=(1+2*s)/(h-1+s);V=s*(2+s)/(1-s-h*s)
    k=(W*(2+1/s+1/(2+1/s))+V*(2+s+1/(2+s)))/(W+V)
    xi=(k-sqrt(k*k-4))/2
    rho=min(.32875,xi+.0025 if a<1 else xi+.014,.94*s)
    if n==60:rho=min(.3243,xi+.0025,.94*s)
    mu=rho/s
    eps=.056 if a<.7 else .12 if a<1.5 else .18
    if n==60:eps=.055 if a<1 else .10 if a<1.5 else .18
    J=8
    while .10*mu**J>1e-5:J+=1
    return xi,mu,J,eps
def certify(lo,hi,n):
    a=I(lo,hi)
    a0=a.mid()
    xi,mu0,J,eps=choose(a0,n)
    q0,X,R=trial(a0,mu0,J,eps)
    # Truncate when the deviation envelope is small enough.
    J=next(j for j in range(3,J+1) if abs(X[j]-q0)<1.2e-5)
    # Recompute with the prescribed continuation from the truncation.
    q0,X,R=trial(a0,mu0,J,eps)
    mu=pt(mu0)
    check(0<mu.l==mu.u<Q)
    Es=[None]+[pt(x-q0) for x in X[1:J+1]]
    Es.append(-mu*Es[-1])
    p0,p1=params(I(lo)),params(I(hi))
    s,r,l,w,q,A,B=[I(min(x.l,y.l),max(x.u,y.u)) for x,y in zip(p0,p1)]
    v=l+I(Q//2)
    C=(2-(1+r)/negexp(a*r/(1+r)))/(a*a)
    for j,e in enumerate(Es[1:],1):
        check((e.l>0 if j%2 else e.u<0) and (q+e).l>0 and (q+e).u<C.l)
    Es[0]=-q
    def probe(i,u):
        # displacement from root l or v, stationary kernel only
        return u*((B if i else -A)+u*(w*s if i else w)*tail(a*u))
    L0=1/(2*(1+exp(-a0/2)))
    for j in range(1,J+1):
        E=Es[j]
        g=I(0)
        for side in [0,1]:
            idx=j-1+side
            x,y=Es[idx],Es[idx+1]
            for i,t in enumerate((l,v)):
                if idx==0 and i==0:u=-l
                else:
                    f=R[idx][i][0]
                    # units of g per switch distance
                    z=2*(1-f if side else f)
                    u=pt(f-(L0+i*.5)+(2*i-1)*eps*E.mid()*.19/z)
                    k=probe(i,u)+(1-t-u)*x+r*(t+u)*y
                    check(k.l>0 if j%2 else k.u<0)
                b=t+u
                check((idx==0 and not i) or (b.l>0 and b.u<Q))
                if not i:left=b
                else:check(left.u<b.l)
                g=g+(1-2*i)*u*(2-2*t-u if side else 2*t+u)
            if j%2 and idx:
                mid=pt((R[idx][0][0]+R[idx][1][0])/2-L0)
                check(left.u<(l+mid).l and (l+mid).u<b.l)
                check((probe(0,mid)+(1-l-mid)*x+r*(l+mid)*y).u<0)
        check(g.l>0 if j%2 else g.u<0)
    D=sym(Es[J])
    # tail sign after dividing through by the signed central deviation E
    margin=0.
    proposal=[]
    for side in (0,1):
        x,y=(I(Q),-mu) if side else ((-1)/mu,I(Q))
        for i,t in enumerate((l,v)):
            z=2*(1-t.mid() if side else t.mid())
            u=-((1-t)*x+r*t*y).mid()/(B if i else -A).mid()
            proposal.append((i,side,x,y,t,z,u))
            margin+=(1-2*i)*u*z
    # margin is used only to propose shifts, never as a proof.
    g=I(0)
    for i,side,x,y,t,z,u0 in proposal:
        u=pt(u0+(2*i-1)*margin*.19/z)
        b=D*u
        check(b.radius()*8<Q and (t+b).l>0 and (t+b).u<Q)
        k=u*((B if i else -A)+b*(w*s if i else w)*tail(a*b))+(1-t-b)*x+r*(t+b)*y
        check(k.l>0)
        g=g+(1-2*i)*u*(2-2*t-b if side else 2*t+b)
    check(g.l>0 and 32*D.radius()<r.l)
    # Hessian on the whole tail
    price=I(0)
    for t,k in [(l,A),(v,B)]:
        d=I(D.radius());b=2*d/k
        check((b*2).u<k.l and (t-b).l>0 and (t+b).u<Q and b.u*4<Q)
        price=price+((1-t+b)*(1-t+b)+r*(t+b)*(t+b))/(k-b-2*d)
    rho=s*mu
    H=32*(1-r)*price/(r*(1-rho*rho))
    check(price.l>0 and H.l>0)
    check(J<n and rho.u*3000<Q*997)
    # upper excess H*r^n*d_J^2*mu^(2*(n-J))
    check(50*H.u*D.radius()**2*r.u**n*mu.u**(2*(n-J))*3000**(2*n)
           <3*Q**(3+3*n-2*J)*997**(2*n))
    return J

def cover(l,u,N):
    if u-l<=Q//128:
        try:
            return (1,certify(l,u,N))
        except ArithmeticError:
            if u-l<Q//65536:raise
    m=(l+u)//2
    n,j=cover(l,m,N)
    k,h=cover(m,u,N)
    return n+k,max(j,h)
if __name__=='__main__':
    check(Q%2==0)
    for l,u,N in [(7*Q//10,(13*Q+4)//5,60),(Q//2,7*Q//10,125)]:
        n,j=cover(l,u,N)
        print('PASS upper 3/50 times (997/3000)^(2n) from n =',N,'bands',n,'longest prefix',j,flush=True)
