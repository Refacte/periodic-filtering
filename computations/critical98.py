'''Arb enclosures for the two parity recurrences. Python-flint 0.9.0.'''
from flint import arb as D, arb_series as P,ctx
from math import factorial as fac,comb
ctx.prec=160
ctx.cap=13
def need(b):
 if not b:raise ArithmeticError
def box(a,b):
 return D(str(a)).union(D(str(b)))
L=box('3.829','3.830017')
b=L/4; C=b.tanh(); r=(-L).exp()
p=P([b,D(1)])
S=((p.exp()-(-p).exp())/2)/p
ch=(p.exp()+(-p).exp())/2
def G(x):
 k=4/(1-r*x)-2-C
 c=(1-x)/(2*(1+x)+C*(1-x))
 g=S[0]-k*S[1]
 e=(k*S[0]-S[1])/g
 F=lambda j,l:b**(j+l-2)*(ch[j]-(l+b*k)*S[j])/(g*fac(l))+(c if j==l==1 else 0)
 D1=4*r/(1-r*x)**2*(S[0]**2-S[1]**2)/g**2+4/(2*(1+x)+C*(1-x))**2
 need(g>D('.65') and k>1 and k<2 and b<1 and c<2)
 return c,e,F,D1
d=D('.001')
a,_,F,D1=G(-1+box(0,1)*d*151/100)
u,v,E,_=G(1-box(0,1)*d)
A=box(1.34,1.35);B=box(0,.0006);K=box(.06,.12)
t=8*d
def bound(R,m):
 h=D(0)
 for n in range(2,13):
    for j in range(n+1):
        l=n-j
        for i in range(j+1):
            for k in range(l+1):
                q=n+i+k
                if q<=m or q%2!=m%2 or q>12:continue
                h+=abs(R(j,l)).upper()*comb(j,i)*comb(l,k)*A.upper()**(j-i)*B.upper()**i*K.upper()**k*t**((q-m)//2)
 return h+1000*t**((13-m+1)//2)
h=bound(E,2);z=bound(F,3)
V=(E(2,0)*A*A+E(1,1)*A+E(0,2)+box(-1,1)*D(".012"))/(v-u)
W=((F(1,1)*A+2*F(0,2))*K+(F(1,1)+2*F(2,0)*A)*B+
    sum(F(i,3-i)*A**i for i in range(4))+box(-1,1)*D(".006"))/(D1*box(.998,1))
need(D('3.830016')/4<(D('3.830016')/2).tanh())
need(D('3.830017')/4>(D('3.830017')/2).tanh())
need(a>D('1.34') and a<D('1.35') and v-u>1 and D1>1)
need(h<D('.012') and z<D('.006'))
need(V>D('.068') and V<D('.112'))
need(W>D('.18') and W<D('.23'))
need(u*(K+A+t*B*K)<D('.00037'))
need(a*(1+t*(A*K+B))<D('1.349'))
print('PASS rate box, nonzero divisors and odd width base')
print('PASS even and odd nonlinear tails below .012 and .006')
print('PASS even center between .068 and .112, odd cubic gain between .18 and .23')
print('PASS even width below .00037, odd width below 1.349')
L=box('3.830016','3.830017')
b=L/4;C=b.tanh();r=(-L).exp()
p=P([b,D(1)])
S=((p.exp()-(-p).exp())/2)/p
ch=(p.exp()+(-p).exp())/2
a,_,F,D1=G(D(-1));u,v,E,_=G(D(1))
V=(E(2,0)*a*a+E(1,1)*a+E(0,2))/v
W=((F(1,1)*a+2*F(0,2))*V+sum(F(i,3-i)*a**i for i in range(4)))/D1
need(D('.0907')<V and V<D('.0908') and D('.2051')<W and W<D('.2054'))
print('PASS limiting gains in (.0907,.0908) and (.2051,.2054)')
