"""Outward scalar bounds for the conformal weight and its angular distortion."""
from flint import arb as B, arb_series as Series, ctx
from math import factorial
assert __debug__
ctx.prec=220
ctx.cap=12
a=B('3.829')
pi=B.pi()
R=4*(a/2).tanh()
assert R>B('3.8298')
# Actual critical estimate below follows from the critical equation tanh(2x)=x.
# tanh(2x)-x is strictly concave for x>0 and crosses at the unique positive root.
assert (a/2).tanh()>a/4
assert 8*B('.957')> B('1.5')*a
print('PASS conformal radius', R.str(12))
v=Series([0,1])
u=(-a-v/2).exp()
ch=((v/4).exp()+(-v/4).exp())/2
sinhc=Series([B(1)/(4**j*factorial(j+1)) if j%2==0 else 0 for j in range(ctx.cap)])
Q=ch.log()-sinhc.log() + ((1-u)/(1+u)/(a/2).tanh()).log()
assert Q.prec>=10 and Q[0].contains(0)
h=[Q[j]/(j+1) for j in range(10)]
s=B('1.06')
assert h[1]>0 and h[1]<B('.010871') and h[2]>B('.00513')
assert -(2-B(1).cosh()).log()-(2-B(1).sinh()).log()-2*(1-(2-a).exp()).log()-2*(1-(-a).exp()).log()<2
x=s/4
tail=sum(abs(h[j])*s**j for j in range(3,10))+2*x**10/11/(1-x)
ang=sum(j*j*abs(h[j])*s**j for j in range(2,10))+2*x**10*(10-9*x)/(1-x)**2
assert tail<B('.00039')
assert ang<B('.028')
assert B('.010871')**2/(4*B('.00513'))+B('.00039')<B('.0062')
print('PASS angular weight', h[1].str(11),h[2].str(11),tail.str(11),ang.str(11))
assert -(2-B(1).sinh()).log()<B('.2')
x=B('.16')
assert B('.2')*(x*(1+x)/(1-x)**3-x)<B('.031')
assert B('.028')+B('.031')<B('.16')
q=B(13)/4
c=B('.32')
assert c*q<s
A=2*pi*pi
rate=(q/2)*(1+B('3.829').log()-q.log()+((1-(-c).exp())/c).log()-B('.0062'))
assert rate>B('1.6282')
def nu(d):return B('1.6281')*d-(d*A/c).log()-1
assert nu(4)>B('.004') and nu(B('4.5'))>B('.70')
assert nu(B('4.6'))>B('.84')
print('PASS chart exponent and remote bounds', rate.str(11), *(nu(B(v)).str(11) for v in ('4','4.5','4.6')))
assert 2*((B('4.6')*A/c).log()+1)<B('13.297')
assert 245*606==148470
assert 2700-2*606==1488
assert B('14.847')-B('13.297')>B('1.5')>B(4).log()
print('PASS block exponents for ceil(9.2K) sites and ceil(2.45K) readings')
