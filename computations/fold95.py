'''Fold enclosure via ramified disk, Python 3 with python-flint 0.9.0.
All formal coefficients through degree 800 are enclosed by Arb. See Fold-review95.md.
The supplied decimal T is a scale parameter, not an assumed exact singularity.'''
from flint import arb as A, arb_series as J,arb_poly as P,ctx
def need(x,*msg):
    if not x:raise ArithmeticError(*msg)
def params(prec=1100):
    ctx.prec=prec
    lam=A('1.14748')
    def theta(L):
        h=L/2;s=(-h).exp();r=s*s
        return (1-r)*(r+4*s-1)-h*s*(r+3)
    for i in range(12):
        L=J([lam,1]);T=theta(L)
        lam=(lam-T[0]/T[1]).mid()
    lam=A(lam,A(2)**(-prec+16))
    need(theta(lam.lower())>0 and theta(lam.upper())<0)
    return lam

def jets(L,D,T):
    s=(-L/2).exp();r=s*s;z=-1/(1+(1-r).sqrt())
    u=1/(2*(1+s));v=u+A(1)/2
    x=[A(0),-T]
    U=[A(0)];V=[A(0)];EU=[A(1)];EV=[A(1)]
    Z=[z**i for i in range(D+1)]
    W=[A(0),x[1]*(r*z-1)]
    def switch(t,Q,E,n):
        g=1-t+r*t
        H=-L*sum(j*Q[j]*E[n-j] for j in range(1,n))/n
        A0=sum(Q[j]*W[n-j] for j in range(1,n))
        return -(g*H+A0)/(1-r-L*g),-(1-t+r*t*Z[n])/(1-r-L*g),H
    for n in range(1,D+1):
        a,b,h=switch(u,U,EU,n)
        c,d,k=switch(v,V,EV,n)
        if n>1:
            e=sum(V[j]*V[n-j]-U[j]*U[n-j] for j in range(1,n))
            y=Z[n]
            x.append(-((1-y)*(2*(v*c-u*a)+e)+2*y*(c-a))/(2*((1-y)*(v*d-u*b)+y*(d-b))))
            W.append(x[-1]*(r*y-1))
        U.append(a+b*x[n]);V.append(c+d*x[n]);EU.append(h-L*U[n]);EV.append(k-L*V[n])
    return x,U,V
def main():
    N=800
    ctx.cap=N+1
    L=params(4600);T=A('0.093560161671187817185546180655240382330976365922264337236294856792')
    s=(-L/2).exp();r=s*s;z=-1/(1+(1-r).sqrt())
    u=1/(2*(1+s));v=u+A(1)/2
    X=jets(L,N,T)
    w=J([0,1]);c=A(3)/4;y=w*(2-c-w)/(1-c*w)
    Y=[J(t)(y).coeffs() for t in X]
    need(1<L<A('1.15') and abs(z)<A('.55') and r<A('.32'))
    ctx.prec=300
    def norm(P,b):
        ans=A(0)
        for l in P[::-1]:ans=abs(l)+b*ans
        return ans
    def run(H,M,inner):
        W=J([0,1])
        x,U,V=map(J,H)
        if inner:
            b=A('.86');B=A(1)
        else:
            b=A('1.02');B=A('1.16')
            need(abs(z)*B*(2-c+B)/(1+c*B)<A('.83'))
            need(abs(z)*b*(2-c+b)/(1+c*b)<A('.73'))
        y,du,dv=[J(t)(z*M) for t in X]
        p=u+U;q=v+V
        k=1-r-x+r*y-L*(1-u+r*u)*(-L*U).exp()
        l=1-r-x+r*y-L*(1-v+r*v)*(-L*V).exp()
        D=(1-p)*l*p-(1-q)*k*q
        Q=(1 if inner else (1-W))/D
        E=D*Q-(1 if inner else (1-W))
        g=[(1-t+r*t)*((-L*h).exp()-1)+(1-r)*h+(1-t-h)*x+r*(t+h)*y
           for t,h in [(u,U),(v,V)]]
        g.append(v*V+V*V/2-u*U-U*U/2+(1-v)*dv-dv*dv/2-(1-u)*du+du*du/2)
        need(all(len(t)==N+1 and norm(t,B)<A('.8') for t in H))
        need(all(t.prec>=N+1 and norm(t.coeffs(),b)<A('1e-55') for t in g))
        need(Q.prec>=N+1 and E.prec>=N+1 and norm(E.coeffs(),b)<A('1e-45'))
        need(norm(Q.coeffs(),b)<200 and norm(Q.coeffs(),B)<1000)
        tail=(b/B)**(N+1)/(1-b/B)
        need(tail<(A('3e-52') if inner else A('2e-44')))
        if inner:
            print('PASS inner polynomial, equations, reciprocal and tail')
            return
        print('PASS outer polynomial, equations, divided reciprocal and tail')
        def point(a):
            t=z*a*(2-c-a)/(1-c*a)
            need(abs(t)<A('.6'))
            x,U,V=[P(j)(a) for j in H]
            Xp,Up,Vp=[P(j)(t)+A(0,'1e-32') for j in X]
            dx,dU,dV=[t*(P(j).derivative()(t)+A(0,'1e-30')) for j in X]
            p=u+U;q=v+V
            k=1-r-x+r*Xp-L*(1-u+r*u)*(-L*U).exp()
            l=1-r-x+r*Xp-L*(1-v+r*v)*(-L*V).exp()
            return (1-p)*l*p-(1-q)*k*q, (l*p*p-k*q*q)*r*dx+k*l*((1-v-Vp)*dV-(1-u-Up)*dU)
        for sign in (-1,1):
            det,_=point(1+sign*A('1e-6'))
            need(-sign*det>A('4e-7'))
        _,adj=point(A(1,'1e-6'))
        need(adj>A('.02'))
        need(P(H[0]).derivative()(1)<-A('.45'))
        print('PASS simple fold test, transversality, negative slope')
    run(X,w,True)
    run(Y,y,False)
if __name__=='__main__':main()
