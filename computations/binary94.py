'''Exact comparisons for the specialization. The arbitrary-order proof is in the paper.'''
from fractions import Fraction as F
from math import comb, factorial
from finite93 import need

def proof(N):
    z=F(-1,2)
    A=[0,F(1)];X=[0,F(1)]
    a=[0,F(1)];b=[0,F(-3,4)];ex=[1,b[1]];y=[1,F(1)]
    def u(k):return (-1)**k-2**k
    def w(k):return (-1)**k+2**k
    for n in range(2,N+1):
        h=sum(j*b[j]*ex[n-j] for j in range(1,n))/n
        a.append(-h/(1+2*z**n))
        b.append((z**n-1)*a[n]/2)
        ex.append(b[n]+h)
        need(ex[n]==-F(3,2)*(1+z**n)*a[n])
        y.append(sum(j*a[j]*y[n-j] for j in range(1,n+1))/n)
        m=n-1
        A.append(3*sum(comb(m,j)*u(j+1)*A[j+1]*w(m-j)*A[m-j] for j in range(m))
                 /(2**m+(-1)**n))
        X.append(A[n]+8*sum(comb(m,j)*A[j+1]*X[m-j] for j in range(m)))
        need(A[n]==8**m*factorial(n)*a[n] and X[n]==8**m*factorial(n)*y[n])
        for t in (A[n],X[n]):need(t.numerator%2==t.denominator%2==1)
    print('PASS exponential and rescaled recurrences through order',N)
if __name__=='__main__':proof(80)
