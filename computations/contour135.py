"""Independently enclose the critical slope and cutoff in 363 from the derivative of w.
No recurrence for Legendre polynomials and no evaluation of the inherited series.
"""
from flint import arb as R, arb_series as S, ctx
assert __debug__
ctx.prec=300
l=R('3.83');h=R('3.831')
for i in range(190):
    a=(l+h)/2
    z=4*(a/2).tanh()-a
    if z>0:l=a
    else:
        assert z<0
        h=a
a=l.union(h)
assert 4*(l/2).tanh()>l and 4*(h/2).tanh()<h
s=(a/2).sinh()
ctx.cap=95
x=S([0,1])
# d/dx of a-2 asinh(s*(1-x)/(1+x)), with square root positive at zero
u=4*s/((1+x)*((1+x)**2+s**2*(1-x)**2).sqrt())
assert u.prec>=90 and u[0].overlaps(a)
def data(c):
    p=1-(-c).exp()
    # On |p|=.75 both unit-root factors are >=1/4, giving 16a <64.
    assert 0<p<R('.28')
    tail=64*p*(4*p/3)**90/(1-4*p/3)
    v=p
    b=w=R(0)
    for i in range(90):
        w+=u[i]*v/(i+1)
        b+=u[i]*v/(i+1)**2
        v*=p
    b=(b+R(0,tail))/(2*c)
    w+=R(0,tail)
    assert w.overlaps(a-2*(s/(2*c.exp()-1)).asinh())
    g=w/(2*(c.exp()-1))
    d=1/(b-g)
    return d*b-(d*R(1).exp()*2*R.pi()**2/c).log(),d,w/c,b
cl=R('.3229607288058110');cr=R('.3229607288058111')
assert data(cl)[0]>0 and data(cr)[0]<0
_,d,q,b=data(cl.union(cr))
assert R('3.994801980321')<d<R('3.994801980323')
assert R('3.24893873308')<q<R('3.24893873310')
assert R('1.62657011315')<b<R('1.62657011316')
print("PASS independent critical bracket and integration",d.str(13),q.str(12),b.str(12))
