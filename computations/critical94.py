'''Exact rational tests of critical leading constants via direct Gram matrices.
The proof for every multiplier is in Section 259. U is divided out here.'''
from math import comb, factorial
from fractions import Fraction as F

def check(ok):
    if not ok:raise ArithmeticError()
def moments(t):
    # sum_i i^j t^i through power 4 by shifting i forward by one
    ans=[1/(1-t)]
    for j in range(1,5):
        ans.append(t*sum(comb(j,k)*ans[k] for k in range(j))/(1-t))
    return ans
def product(u,v,s):
    p,j=u;q,k=v
    G=moments(p*q)
    # Cost before applying the projection, by direct square completion.
    return ((1-s*s)*int(j==k==0)+
            sum((p*comb(j,a)+s*int(j==a))*(q*comb(k,b)+s*int(k==b))*G[a+b]
                for a in range(j+1) for b in range(k+1)))
def direct(s,m):
    v=[(p,j) for p in (-s,s) for j in range(m)]+[(-s,m)]
    A=[[product(x,y,s) for x in v] for y in v]
    while len(A)>1:
        check(A[0][0]>0)
        A=[[A[i][j]-A[i][0]*A[0][j]/A[0][0] for j in range(1,len(A))]
           for i in range(1,len(A))]
    return A[0][0]*F(1,4**m)
def checkParity():
    # Signed quadratic residue from true second step and fitted multiplier.
    for delta in (F(-1,7),F(1,3),F(1,11)):
        for g in (F(1),F(2,3)):
            for d in (F(1,3),F(2,5)):
                a=-d;b=-d-2*g*delta**2
                for i in range(10):
                    raw=delta*(a*b*i*i-a*a*i*(i-1))/8
                    check(raw==g*delta**3*d*(F(i*i,4)+i*d/(8*g*delta**2)))
if __name__=='__main__':
    checkParity()
    for s in [F(1,30),F(147,1000),F(3,20),F(1,2),F(9,10),F(99,100)]:
        r=s*s
        check(direct(s,1)==r*r/((1-r)*(1+r)**2))
        check(direct(s,2)==4*r**4/((1-r)**3*(1+r)**4))
    print('PASS signed parity and 12 exact Gram matrix minima')
