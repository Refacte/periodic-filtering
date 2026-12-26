'''Interval check for the first coefficient of the determinant on all rates.'''
from flint import arb as D,ctx
from math import factorial
ctx.prec=160
def S(x,j):
    t=sum(x**i/(D(factorial(i))*(i+j+1)) for i in range(j%2,48,2))
    return t+D(0,D(2)*2**48/factorial(48))
def need(c):
    if not c:raise ArithmeticError
for i in range(512):
    a=D(2*i+1,1)/1024
    r=(-4*a).exp()
    s=(-2*a).exp()
    v=(2*a).exp()
    x=(v-1)/(v+1)
    t=S(2*a,0)
    beta=((1+r)*(2*t-1)+8*s*t)/(2*t+1)
    need(beta*beta-4*r>0)
    z=-2/(beta+(beta*beta-4*r).sqrt())
    k=x+2*(1+z)/(1-z)
    val=(2-2*x*k)*S(a,0)+((x*x-3)*a+2*(x-k))*S(a,1)+2*x*a*S(a,2)
    need(val>D('.7'))
print("PASS first Jacobian coefficient above .7 times first width in 512 rate cells")
