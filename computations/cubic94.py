from jet93 import J,orbit_params,rates,show
from finite93 import R,I,threshold,pos
l=1147479794811413773671267222328878208852
a=R(l,10**39);b=R(l+1,10**39)
pos(threshold(a));pos(-threshold(b))
L=J(I(a.l,b.h),1)
r,A,z,sig,_,_,_,_,beta,gamma=orbit_params(L)
show("beta",beta.a);show("gamma",gamma.a)
s=(L/2).negexp()
xi=-s*z
h=s*z**3
_,_,_,a,b,_=rates(L)
U=s*a/(2*xi)
V=U*gamma**2*(1+xi*h)**2/(1-h**2)
rho=J(1)
for i in range(3):
    t=s*z**i
    rho=rho*((h-t)/(1-h*t))
show("fixed d=3",(V*rho**2).a);show("free d=3",(V*rho**4).a)
