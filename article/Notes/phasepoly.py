"""Exact triangular polynomial subtraction in the weighted parameter layers."""
from fractions import Fraction as Q
from math import comb
from functools import lru_cache as cache
@cache(None)
def A(n):
 if n==0:return Q(1)
 return -sum(A(n-i)*Q((-1)**i,i+1) for i in range(1,n+1))
def C(j):return (-1)**j*A(2*j)
def B(j):return (-1)**j*A(2*j+1)
def inv(k,n):
 return Q(comb(k+n-1,n)*(-1)**n,2**(k+n))
@cache(None)
def E(i,j):
 z=-Q(i==j==0)
 for h in range(j+1):
  T=Q(2*(-1)**h,2*h+1)*inv(2*h+1,i)
  if h==0:
   L=Q(2*(-1)**(i+1),i*2**i) if i else Q(0)
  else:L=Q((-1)**(h+1),h)*inv(2*h,i)
  z+=C(j-h)*T+B(j-h)*L
 return z
@cache(None)
def P(i,j):
 if i<=0:return Q(0)
 return 2*U(i+1,j,i+2*j,True)/i
@cache(None)
def U(i,j,m,omit=False):
 z=E(i,j)
 for k in range(j+1):
  a=j-k
  for h in range(a+(i+1)//2,min(i+a,m-2*k)+1):
   b=i-(h-a)
   if not a+b or h<=0 or (omit and a==0 and b==1):continue
   z-=P(h,k)*Q(comb(h,a)*comb(h-a,b),2**(a+b))
 return z
