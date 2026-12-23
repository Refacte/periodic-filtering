'''Diagnostic only. Floating test of the sequential fourth-order prediction.
Run beside sharp82.py with Python -B. Columns k, iteration number, supremum of
stationarity residual, scaled signed knot error, predicted coefficient and
scaled leading Taylor cost. No interval certificate is claimed.
'''
from pathlib import Path
import sys
if not Path(__file__).with_name("sharp82.py").exists():
    sys.path.insert(0,str(Path(__file__).with_name('filter82')))
from sharp82 import ramp
import numpy as np
from scipy.linalg import solve_banded
for k in (8,16,32,64,128,256,512,1024,2048):
 p=np.array([[v-w for v,w in zip(ramp(j,k),ramp(j-1,k))] for j in range(k+1)],float)
 c=np.zeros((k+1,8));c[:,2:]=p/np.arange(1,7)/np.arange(2,8)
 Q0=np.r_[3*p[:,0]/32,0]
 Q=Q0.copy()
 def F(Q):
  c[:,0]=Q[:-1];c[:,1]=np.diff(Q)-c[:,2:].sum(axis=1)
  d=c[:,1:]*np.arange(1,8)
  val=lambda x:np.polynomial.polynomial.polyval(x,c.T,tensor=False)
  der=lambda x:np.polynomial.polynomial.polyval(x,d.T,tensor=False)
  l=np.zeros(k+1);r=1+l
  for z in range(40):
   t=(l+r)/2;mask=der(t)<0
   l=np.where(mask,t,l);r=np.where(mask,r,t)
  m=(l+r)/2
  def root(a):
   b=m
   for _ in range(55):
    t=(a+b)/2;mask=val(t)<0
    b=np.where(mask,t,b);a=np.where(mask,a,t)
   return a
  x,y=root(0),root(1)
  act=val(m)<0
  R=np.where(act,.5-y*y+x*x,.5);L=np.where(act,.5-2*(y-x)+y*y-x*x,.5)
  G=R[:-1]+L[1:]
  a,b,w=0,0,0
  for t in (x,y):
   f=np.where(act,2/np.maximum(1e-30,abs(der(t))),0)
   a=a+f*(1-t)**2;b=b+f*t*t;w=w+f*t*(1-t)
  band=np.array([np.r_[0,w[1:-1]],a[1:]+b[:-1],np.r_[w[1:-1],0]])
  return G,band
 for it in range(20):
  G,H=F(Q)
  if np.linalg.norm(G,np.inf)<1e-12:break
  step=solve_banded((1,1),H,-G)
  for i in range(25):
   t=Q.copy();t[1:-1]+=step*2.**(-i)
   if np.linalg.norm(F(t)[0])<np.linalg.norm(G):
    Q=t;break
  else:break
 print(k,it,np.linalg.norm(G,np.inf),(Q-Q0).sum()*k*k,25/144,256*((Q-Q0).sum()*k*k)**2,flush=True)
