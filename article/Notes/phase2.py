"""Independent critical second-derivative coefficient certificate."""
from phasepoly import Q,C,P,U,comb
from flint import arb as A,ctx
if not __debug__:raise RuntimeError('assertions required')
assert C(3)==Q(863,60480)
ctx.prec=384
def ball(q):
 return A(q.numerator)/q.denominator
m=32
N=512
K=12
for j in range(3):
 for i in range(m+2-2*j):assert U(i,j,m)==0
assert sum(i*i*abs(P(i,j))*Q(5,8)**i for j in range(3) for i in range(1,m+1-2*j))<5
def hor(x,j=0,d=0):
 v=A(0)
 for i in range(m-2*j,d-1,-1):
    v=x*v+ball(P(i,j))*comb(i,d)*(2 if d==2 else 1)
 return v
def second(x,h,k):
 return (2/(5*x**5)+1/(4*x**4)-1/(18*x**3)+1/(24*x**2)-19/(360*x)-3*abs(x).log()/80+hor(x,2)
 +h*(2/x**4+1/x**3-1/(6*x**2)+1/(12*x)+hor(x,1,1))
 +h*h/2*(4/x**3+1/x**2+hor(x,0,2))
 +k/2*(-2/x**2-1/x+hor(x,0,1)))
x=A(-1);h=A(0);k=A(0)
for _ in range(N):
 x,h,k=x+x*x/2,(1+x)*h+A(1)/2,(1+x)*k+h*h
neg=second(x,h,k)
def xi2(t):
 y=2*(t*(2**(K-2))).exp()+A(-1,1)
 h=A(0,1)
 k=A(0,1)
 for _ in range(K+N):
    y=(2*y-1).sqrt()
    h=(h-A(1)/2)/y
    k=(k-h*h)/y
 return second(y-1,h,k)-neg+A(0,ball(Q(4*3000000*12,N*64**28)).upper())
if __name__=='__main__':
 print("Truncation",float(Q(4*3000000*12,N*64**28)))
 for i in range(17):
    print(i,xi2((A(2).log()*i/16).exp()))
