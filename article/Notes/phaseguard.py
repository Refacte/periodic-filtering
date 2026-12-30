"""Outer blocks and central Taylor bounds. Run with python-flint and assertions."""
from flint import arb,arb_series as S,arb_mat,ctx
from math import comb,factorial
from fractions import Fraction as Q
from phasepoly import C,B,P,U
def ball(x):
 return arb(x.numerator)/x.denominator
def setup(k=90,prec=950):
 global v,c,b,p
 ctx.prec=prec
 ctx.cap=k+1
 v=S([0,1])
 c=S([ball(C(j)) for j in range(k+1)])
 b=S([ball(B(j)) for j in range(k+1)])
 p=[S([ball(P(i,j)) for j in range((20-i)//2+1)]) for i in range(21)]
def Z(x):
 # x is a scalar series in v, same nonzero sign near 0.
 d=x*x+v
 assert x.prec==ctx.cap
 xv=S([i*x[i] for i in range(ctx.cap)])
 y=(2*x-4*xv)/d
 assert y.prec==ctx.cap
 g=S([y[i]/(2*i+1) for i in range(ctx.cap)])
 f=p[-1]
 for t in reversed(p[:-1]):f=f*x+t
 return c*g-b*d.log()+f
def back(x,n):
 for _ in range(n):x=(1+2*x-v).sqrt()-1
 return x
def forward(n):
 x=S([-1])
 for _ in range(n):x=x+(x*x+v)/2
 return x
def right(r):
 y=1+r
 for _ in range(14):y=(1+y*y)/2
 z=S([y]+[arb(0,7**j) for j in range(1,ctx.cap)])
 for _ in range(14):z=(2*z-1-v).sqrt()
 return z-1
def outer(n=256,k=90):
 setup(k)
 cos=[(arb.pi()*j/(2*n)).cos() for j in range(4*n)]
 neg=Z(forward(6))
 rows=[]
 for i in range(n):
    r=arb(31)/20+3*cos[2*i+1]/4
    f=Z(back(right(r),8))-neg
    assert f.prec>=k+1
    rows.append([f[j] for j in range(3,k+1)])
 ctx.prec=180
 mat=arb_mat([[(1 if j==0 else 2)*cos[((2*i+1)*j)%(4*n)] for i in range(n)] for j in range(n)])
 d=mat*arb_mat(rows)
 rho=arb(6)/5
 R=arb(4)/25
 u=arb(1)/10
 M=10**8
 h=u/R
 extra=M/u**3*h**(k+1)/(1-h)
 cheb=4*M*rho**(1-n)/(rho-1)/R**3/(1-h)
 print('tail',extra.str(7),cheb.str(7))
 def terms(j):return sum(abs(d[i,j-3]) for i in range(1,n))/n
 z=d[0,0]/n+arb(0,terms(3)+cheb)
 print('cubic',z.str(18))
 b=sum((terms(j)+abs(d[0,j-3])/n)*u**(j-3) for j in range(4,k+1))+extra+cheb
 print('higher',b.str(10))
 assert z>-ball(Q(633,10000)) and z<-ball(Q(632,10000)) and b<ball(Q(54,10000))
def central():
 m=20
 top=52
 d=Q(13,50)
 v=Q(1,10)
 # Absolute error in each sum beyond total weight 52.
 cut=Q(1,10**11)
 assert 12*53**3*(1/d)**8*(d*Q(4,3))**53 < cut
 assert 12*3**8*Q(4,9)**53 < cut
 D={(j,k):cut for j in range(3) for k in range(4-j)}
 a=b=cut
 for j in range(0,top//2+1):
  for i in range(0,top-2*j+1):
   u=abs(U(i,j,m))
   if not u:continue
   assert i+2*j>=m+2
   if j<=2:
    for k in range(4-j):D[j,k]+=u*comb(i,k)*factorial(k)*d**(i+2*j-8)
   elif i>=2:a+=u*d**(i-2)*v**(j-3)
   else:b+=u*d**i*v**(j-4)
 f=Q(9,4);g=2*f**3;h=12*f**5
 r2=D[2,0]+f*D[1,1]+(g*D[0,1]+f*f*D[0,2])/2
 r3=f*D[2,1]+(g*D[1,1]+f*f*D[1,2])/2+(f**3*D[0,3]+3*f*g*D[0,2]+h*D[0,1])/6
 rc=27*D[0,0]+9*(D[1,0]+f*D[0,1])+3*r2
 print('m',m,'a,b,r2,r3,rc',*[float(x) for x in (a,b,r2,r3,rc)])
 assert a+2*b+r3+rc<Q(1,20000)
 assert sum(abs(P(i,j))*3**i*Q(4,25)**j for i in range(1,m+1) for j in range((m-i)//2+1))<2*10**7
 assert C(3)==Q(863,60480) and 0<C(5)<Q(1,100)
 # Direct real and complex domain guards. Lower entries are rounded down.
 def rev(x,v,seq):
    for y in seq:
        y=Q(y,1000)
        assert y>-1 and (1+y)**2<=1+2*x-v
        x=y
 rev(Q(4,5),Q(1,10),[575,431,327,246,179,121,68,17])
 rev(Q(64,100),Q(4,25),[456,323,218,129,47,-34,-122,-228])
 x=-1
 for i in range(6):x=x+(x*x+v)/2
 assert x<0
 x=-Q(1)
 for i in range(6):x+=x*x/2
 assert -Q(201,1000)<x<0
 for j in range(2):
    x=-Q(1)
    for i in range(6):
        y=x+(x*x+Q(4*j,25))/2
        assert -1<y<Q(3,25)
        x=y
 y=Q(23,10)
 for k in [1367,933,693,545,446,376,324,284,253]:
    x=Q(k,1000)
    assert x+x*x/2>=y
    y=x
if __name__=='__main__':
 if not __debug__:raise RuntimeError('enable assertions')
 central()
 outer()
 print('PASS central and outer coefficients, 256 nodes and 90 Taylor degrees')

