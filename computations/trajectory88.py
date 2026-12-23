import numpy as np
from scipy.linalg import solve_banded
from math import exp,sqrt,expm1
from scipy.optimize import brentq
h=brentq(lambda h:2*np.tanh(h)-h,1,2,xtol=1e-15)
rho=1/np.tanh(h); K=.389788878693*rho;gam=472.292313066523*rho
def solve(a,n,xinit=None):
 r=exp(-a);l=1/(2*(1+sqrt(r)))
 q=(1-4*l*exp(-a*l))/(a*a)
 j=np.arange(n+2)
 x=q-(-1.)**j*.004
 x[0]=0.; x[-1]=q
 if xinit is not None:
  m=len(xinit)-2
  x[0:m+1]=xinit[:-1]+q
  if m<128:
   for i in range(m+1,n+1):x[i]=x[i-2]
  else:
   p=m-12
   R=(x[p-1]-x[p])/2
   alpha=((x[p]+x[p-1])/2-q)/(R*R)
   assert abs(alpha)<100
   vv=j[m+1:-1]
   U=R*np.sqrt(p/vv)
   x[m+1:-1]=q-(-1.)**vv*U+alpha*U**2
 C=(2-(1+r)*exp(a*r/(1+r)))/a**2
 def valid(x): 
  u,v=x[:-1],x[1:]
  b=(1-r)/a+a*(r*v-u)
  if np.min(x)<0 or np.max(x)>=C or np.min(b)<=r or np.max(b)>=1:return False
  t=-np.log(b)/a
  return np.max(u+t*(r*v-u)+(b-1+(1-r)*t)/(a*a))<-1e-10
 assert valid(x)
 for it in range(60):
  x1,x2=x[:-1],x[1:]
  def switches(t0,first):
   t=np.full_like(x1,0. if first else 1.)
   for i in range(30):
      e=np.exp(-a*t);g=x1+t*(r*x2-x1)+(e-1+(1-r)*t)/(a*a)
      k=r*x2-x1+(-a*e+1-r)/(a*a)
      t-=g/k
      if first:t[0]=0.
      if np.max(abs(g))<1e-15:break
   check=np.max(abs(g))
   assert check<1e-12,(it,check,t[:5])
   return t,2/np.abs(k)
  v,p=switches(l,True);w,f=switches(l+.5,False)
  assert min(w-v)>0 and min(v)>=0 and max(w)<1 and np.min(x)>=0
  G=1-(w[:-1]**2-v[:-1]**2)-(w[1:]-v[1:])*(2-w[1:]-v[1:])
  bc=p*v*(1-v)+f*w*(1-w)
  diag=(r*(p*v*v+f*w*w))[:-1]+(p*(1-v)**2+f*(1-w)**2)[1:]
  A=np.array([r*bc[:-1],diag,bc[1:]])
  d=solve_banded((1,1),A,G)
  z=1.
  tt=x.copy()
  while z>1e-12:
    tt[1:-1]=x[1:-1]-z*d
    if valid(tt):break
    z/=2
  assert z>1e-12,(it,np.max(abs(G)),tt[:6])
  x=tt
  if max(abs(G))<1e-12:break
 assert max(abs(G))<1e-12 and max(x)<(2-(1+r)*exp(a*r/(1+r)))/a**2
 return x-q,max(abs(G))
for n in (16384,65536,65537):
 for sig in (-6,0,6):
   x=None
   for m in [4,8,12,16,20,24,32,40,48,56,64,128,256]+[2**i for i in range(9,17) if 2**i<n+64]+[n+64]:x,err=solve(2*(h-sig/n),m,x)
   obs=abs(x[n])*sqrt(n);print("adjacent average", round((abs(x[n])+abs(x[n-1]))*sqrt(n)/2,9))
   expected=1/sqrt(gam)*(sqrt(K*sig/expm1(K*sig)) if sig else 1)
   print(n,sig,round(obs,9),round(expected,9),round(obs/expected-1,8),err)
