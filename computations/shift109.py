"""Shifted-lattice stress certificate on Y=1/4-46i. Use python-flint 0.9.0 from the edition root.
Rounded points are proposals. Bounds use the residual of the whole bi-infinite orbit.
See Horn109.md for the analytic tail and the forcing norm.
"""
from pathlib import Path
src=Path("infinity100.py").read_text().split("print('PASS invariance")[0]
exec(src)
from flint import acb as Z
fast=chi-2*a
fp=P([j*v for j,v in enumerate(f)][1:])
gp=P([j*v for j,v in enumerate(g)][1:])
Rframe=[fp,P([1]),gp,P([fast])]
L=mul(AA,Rframe)
H=mul(adj(L),[q(X0) for q in mul(BB,Rframe)])
DL=det(L)
# Cauchy on 1/4 for the tails. See the bounds on f, f' and V in the proof.
tail=B(10)**21*(4*w)**m/(1-4*w)
need(all(q.prec>=m for q in [*L,DL,H[1],H[3]]))
need(abs(DL[0])-norm(DL,w,1)*w-tail>6)
need(all(norm(q,w)+tail<7 for q in L))
need(norm(H[1],w)+tail<1 and norm(H[3],w)+tail<1)
need(max(abs(fast),1)<2)
need(all(sum(abs(k*q[k])*B('.21')**(k-1) for k in range(1,61))<5
         for q in [f,g]))
print('PASS tangent-fast frame, determinant >6, entries <7, delayed fast column after inversion <1/6')
ctx.prec=560
from fold105 import calc
N=4800
V=46
def eq(z,t,side):
    # Separate implementation of the two analytic rows.
    w=1+z
    e=(a*t).exp()
    s=(a*w).sinh()/w
    c=(a*w).cosh()
    if side==1:
        return (2-chi)*z+w*t, -r*e*(c+(chi+2-t)*s)/a**2
    return (2+chi)*z-w*t, e*(c+(chi-2-t)*s)/a**2
def poly(t,p):
    v=0
    for x in p[::-1]:
        v=t*v+x
    return v
def reference(y,sign):
    u=y
    for k in range(7):
        u=(u-(u-y-rho*u.log())/(1-rho/u)).mid()
    need(u.imag<-26 and abs(u-y-rho*u.log())<B('1e-136'))
    # Solution of u=y+rho log(u) lies within twice the residual.
    u=u+Z(B(0,B('2e-136')),B(0,B('2e-136')))
    t=sign*u.rsqrt()
    return poly(t,f),poly(t,g),t
def normpair(u,v):
    return abs(u)+abs(v)
def checkres(state,other,tol):
    u,v=eq(*state,-1)
    z,t=eq(*other,1)
    need(abs(u+z)<tol and abs(v+t)<tol)
def ret(Y):
    A,T=Y
    G=((2-chi)*A+(1+A)*T).mid()
    F=(r*calc(1+A,T,a,chi,2)[0]).mid()
    T=-T
    for _ in range(9):
        v=2+chi-T;w=(2+chi-G)/v
        b,d,e,_,_=calc(w,T,a,chi,-2)
        corr=((b-F)/(e+d*w/v)).mid()
        T=(T-corr).mid()
        if abs(corr)<B('1e-67'):break
    return ((2+chi-G)/(2+chi-T)-1).mid(),T
def verify(sign):
    y=Z(B(1)/4,-V)
    A,T,_=reference(y+N,sign)
    state=A.mid(),T.mid()
    need(normpair(state[0]-A,state[1]-T)<B('1e-112'))
    checkres(state,reference(y+N+1,-sign)[:2],B('1e-87'))
    for j in range(N-1,-N-1,-1):
        last=state
        state=ret(last)
        checkres(state,last,B('1e-112'))
        A,T,t=reference(y+j,sign*(-1)**j)
        need(normpair(state[0]-A,state[1]-T)<B('1e-16'))
    A,T=state
    pr=[u-fast*v for u,v in zip(g,f)]
    dp=[j*v for j,v in enumerate(pr)][1:]
    for _ in range(5):t=(t-(poly(t,pr)-T+fast*A)/poly(t,dp)).mid()
    U=1/t**2
    d=(U-rho*U.log()-(y-N)).mid()
    need(abs(d)<B('1e-58'))
    checkres(reference(y-N-1+d,-sign)[:2],state,B('1e-87'))
    print('PASS character',sign,'9600 internal residuals < 1e-112, two joins < 1e-87')
    return d
dp=verify(1)
dm=verify(-1)
pi=B.pi()
# Only the difference of characters enters the odd coefficient.
p=(dp-dm)*(pi*V).exp()*Z(0,pi/4).exp()/2
need(B('.10609434544')<p.real<B('.10609434545'))
need(B('.02609072040')<p.imag<B('.02609072041'))
print('PASS phase-corrected shift difference times exp(46 pi)/2 in (.1060943,.1060944) + i (.0260907,.0260908)')
def tailbound():
    r=B(N-2)/2
    return 5*B('1e-25')*r**B('1.5')*(25/r)**30*(1+B(N+2)/B('27.5'))
bound=2*tailbound()+(N+3)**2*(2*B('1e-87')+2*N*B('1e-112'))
need(bound<B('1e-76'))
need(10**5*bound*(V*pi).exp()+((81-2*V)*pi).exp()/(1-(-2*(V-27)*pi).exp())<B('4.2e-9'))
D=Z(B('.10609435',B('6.1e-8')),B('.02609075',B('6.1e-8')))
omega=B('1.82134305',B('1e-8'))
coef=-D*Z(0,-pi*omega).exp()/2
need(B('-.03928')<coef.imag<B('-.03927'))
print('PASS tails, forcing, discarded odd harmonics, Im of upper jump coefficient in (-.03928,-.03927)')

slope=-coef.imag*(pi**2).exp()/pi
need(B(241)<slope<242)
need(B('3.14159')<pi<B('3.14160'))
need(B('.03927')*sum((B('3.14159')**2)**k/B.fac_ui(k) for k in range(25))/B('3.14160')>241)
print('PASS phase-corrected midpoint in (.10609434544,.10609434545)+i(.02609072040,.02609072041), error below 4.2e-9')
print('PASS positive signed lower bound > 241 and < 242')
