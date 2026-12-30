"""Numerical constants in the remote sensitivity theorem."""
from flint import arb,ctx
from locate import ball,parse,terms
ctx.prec=192
if not __debug__:raise RuntimeError('Enable assertions')
L=43
Q,P=ball('1.7e-17'),ball('2.2e-19')
p=ball('2e-19')
h=999444758
rows=terms(parse([('.001',1),(43,1,62000000000)]))
def m(j):
    return sum(c*(-r*j).exp() for r,a,c in rows)
assert arb(-43).exp()>p
assert m(h+1)>ball('1.6e-17')*m(h) and m(h+1)<Q*m(h)
assert m(h-1)<P*m(h-2)
t=(17*P).sqrt()
assert 5*L*t/(1-t)<ball('.003')
assert ball('.312')*ball('.688')**2>ball('.003')*ball('.312')+2*Q
assert (5*Q)**4<p/32
a=ball('2.5e-6')
assert (4*17*P).root(3)+t<a
assert L*a<ball('.01')
assert (1-5*Q)**2-5*L*t>ball('.9')
assert 25/(1-t)**2/ball('.9')<40
assert 96*L*a+120*L*Q/(p/32).sqrt()<ball('1/64')
assert ball('.312')**2+ball('.0017')+16*Q<ball('.32')**2
assert ball('.68')**2*ball('.688')>ball('1/4')
assert ball('1/4')-ball('14/64')==ball('1/32')
print('PASS paired sensitivity constants')
A=(arb(2).log()*62000000000-ball('42.999')*(h+1)).exp()
r=arb('-.001').exp()
s=arb(-43).exp()
assert A<12 and 1/(1-r)+A/(1-s)<1014
assert 1+A*(s/r)**4<ball('1.01')
assert (1+A*(s/r)**3)/r<2
assert r**2>ball('.99')
assert 13+32*(ball('1.01')+169)/ball('1.6e-17')<ball('3.5e20')
assert 14*P*ball('3.5e20')<1100
err=4*(arb(1100)/64**24/ball('.99')).root(3)+4*(ball('1.01')*arb(-100).exp()/ball('.99')).root(3)
assert err<ball('2e-13')
print('PASS 48 fast cells and 100000 suffix cells, analytic dimension example',err.str(11))
