"""Exploratory midpoint test only. The proof uses horn109.py with full residual enclosures."""
from flint import acb as Z,arb as B,ctx
from pathlib import Path
from fold105 import calc
exec(Path('profiles99.py').read_text().split('f,g=solve(210)')[0])
f,g=solve(60)
ctx.prec=425
fast=chi-2*a
def pol(u,x):
    v=0
    for z in u[::-1]:v=v*x+z
    return v
def coord(y):
    u=y
    for j in range(8):
        u=(u-(u-y-rho*u.log())/(1-rho/u)).mid()
    return u.rsqrt()
def point(Y,sign):
    t=sign*coord(Y)
    return pol(f,t).mid(),pol(g,t).mid()
def probe(N,V,sign):
    y=Z(0,-V)
    A,T=point(y+N,sign*(-1)**N)
    for j in range(2*N):
        G=((2-chi)*A+(1+A)*T).mid()
        F=(r*calc(1+A,T,a,chi,2)[0]).mid()
        T=-T
        for _ in range(8):
            v=2+chi-T;w=(2+chi-G)/v
            b,d,e,_,_=calc(w,T,a,chi,-2)
            corr=((b-F)/(e+d*w/v)).mid()
            T=(T-corr).mid()
            if abs(corr)<B('1e-55'):break
        A=((2+chi-G)/(2+chi-T)-1).mid()
    t=sign*(-1)**N*coord(y-N)
    p=[t-fast*u for u,t in zip(f,g)]
    q=[j*v for j,v in enumerate(p)][1:]
    for _ in range(5):t=(t-(pol(p,t)-T+fast*A)/pol(q,t)).mid()
    U=1/t**2
    d=U-rho*U.log()-(y-N)
    C=d*(V*B.pi()).exp()
    print('probe',N,V,sign,'shift',d.str(10),'C',C.str(15),'fold',(C*Z(0,-B('1.82134305')*B.pi()).exp()).str(12),flush=True)
if __name__=='__main__':
    for V,N in [(15,300),(25,600),(35,1200),(42,2200)]:
        probe(N,V,1)
