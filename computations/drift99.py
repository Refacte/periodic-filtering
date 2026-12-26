'''Outward enclosures for the linear parity drift of §325.
Run with Python 3 and python-flint 0.9.0. A series in u below extracts the
constant or linear term at epsilon=0. No truncation of a nonzero u is used.'''
from flint import arb as B, arb_series as P, ctx
from math import factorial as fac, comb
ctx.prec=290
ctx.cap=4
def need(c):
    if not c: raise ArithmeticError
def onset():
    left=B('3.830016')/4
    right=B('3.830017')/4
    def f(a):return (2*a).tanh()-a
    need(f(left)>0 and f(right)<0)
    for _ in range(110):
        mid=(left+right)/2
        if f(mid)>0:left=mid
        else:
            need(f(mid)<0)
            right=mid
    return left.union(right)
def data(a,x):
    r=(-4*a).exp()
    e=a.exp()
    ch=(e+1/e)/2
    sh=(e-1/e)/2
    chi=sh/ch
    C=[(ch if j%2==0 else sh)/fac(j) for j in range(6)]
    S=[sh/a]
    for j in range(1,6):
        S.append((C[j-1]/j-S[j-1])/a)
    k=4/(1-r*x)-2-chi
    c=(1-x)/(2*(1+x)+chi*(1-x))
    g=S[0]-k*S[1]
    G=(k*S[0]-S[1])/g-c
    D=4*r/(1-r*x)**2*(S[0]**2-S[1]**2)/g**2+4/(2*(1+x)+chi*(1-x))**2
    def q(d,A,B=0,K=0):
        # Coefficient of y^d in sum F_jl(Ay+By^2)^j(y+Ky^2)^l.
        t=0
        for n in range(2,d+1):
            for j in range(n+1):
                l=n-j
                v=(C[j]-(l+a*k)*S[j])*a**(n-2)/(g*fac(l))
                if j==l==1:v+=c
                for i in range(j+1):
                    b=d-n-i
                    if 0<=b<=l:
                        t+=v*comb(j,i)*comb(l,b)*A**(j-i)*B**i*K**b
        return t
    return c,G,D,q
u=P([0,1])
a=onset()
A,zero,D,Qo=data(a,B(-1))
_,V,_,Qe=data(a,B(1))
need(D>1 and V>1 and zero.contains(0))
K=Qe(2,A)/V
W=Qo(3,A,0,K)/D
need(K>0 and W>0)
ad=data(a+u,B(-1))[1][1]
need(ad>0)
a0=-D/(2*ad)
aa=a+a0*u
A0=data(aa,-1+u/2)[0][1]
A1=-A*A+A*A*K/W
B1=(A+K)/4
def terms(m):
    c,G,_,Q=data(aa,1-m*u)
    Kd=((Q(2,A+u*(A0+A1*B(m-1)/2))+
            u*Qe(4,A,0,K)*(m-1)/(2*W))/G)[1]
    return Kd
K0=terms(0)
K1=terms(1)-K0
def drift(m):
    c,_,_,Q=data(aa,-1+u*B(2*m+1)/2)
    Dd=data(aa,-1+u*B(m+1)/2)[2]*(1-u*m/2)
    o=B(m-1)/3
    e=B(2*m+1)/3
    R=Q(3,A+u*(A0+A1*o),u*B1*e,K+u*(K0+K1*e))
    return ((R+u*Qo(5,A,0,K)*(m-1)/(3*W))/Dd)[1]/W
gamma0=drift(0)
gamma=drift(1)-gamma0
print('PASS critical rate bracket and nonzero divisors')
for name,val in (('a0',a0),('A0',A0),('A1',A1),('B1',B1),('K0',K0),('K1',K1),
                 ('gamma0',gamma0),('gamma',gamma),('3 gamma/2',3*gamma/2)):
    print(name,val.str(14))
need(B('1.88094') < 3*gamma/2 < B('1.88095'))
need(B('.32979') < gamma0 < B('.32980'))
# Separate numerical challenge, no role in proving the asymptotic.
# Use the earlier unscaled recurrence unchanged except for returning arrays.
from pathlib import Path
src=Path(__file__).with_name("jets96.py").read_text(encoding="utf8").split("if __name__")[0]
need(src.count("return True")==1)
exec(src.replace("return True","return z,U,V"))
ctx.prec=1400
for rate in ('3.83001609630','3.830015','3.83'):
    z,U,V0=jets(rate,64)
    eps=1-z*z
    t=-2*(U[1]+V0[1])
    need(eps>0 and eps*31<B('.001') and t>0)
    hm=[B(0)]
    for m in range(1,65): hm.append(hm[-1]+1/B(m))
    for m in range(1,32):
        To=-B(m)/2+B(3)/4*(2*m+1)*(2*hm[2*m+1]-hm[m]-2)
        Te=-B(m-1)/2+B(3)/2*m*(hm[m]-1)
        p=-2*(U[2*m+1]+V0[2*m+1])*eps**m/t**(2*m+1)
        k=-2*(U[2*m]+V0[2*m])*eps**(m-1)/t**(2*m)
        dp=(p/(B(comb(2*m,m))/4**m*(2*W)**m)).log()
        dk=(k/(K*(2*W)**(m-1))).log()
        need(abs(dp-eps*(gamma*To+gamma0*m))<3*(eps*m)**2)
        need(abs(dk-eps*(gamma*Te+gamma0*(m-1)+(K1*m+K0)/K))<3*(eps*m)**2)
print('PASS 186 direct unscaled comparisons of both centered profiles')
