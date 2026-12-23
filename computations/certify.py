"""Integer/rational checks of every stated transition bracket and the
single-pole comparison. No floating-point arithmetic or external packages."""
from fractions import Fraction as F
from math import isqrt

def require(cond):
    if not cond: raise ArithmeticError('Interval test failed')

class Box:
    def __init__(self,a,b=None):
        self.l=F(a)
        self.r=self.l if b is None else F(b)
        require(self.l<=self.r)
    def __add__(x,y):
        y=box(y)
        return Box(x.l+y.l,x.r+y.r)
    __radd__=__add__
    def __neg__(x):return Box(-x.r,-x.l)
    def __sub__(x,y):return x+(-box(y))
    def __rsub__(x,y):return box(y)-x
    def __mul__(x,y):
        y=box(y)
        s=[a*b for a in [x.l,x.r] for b in [y.l,y.r]]
        return Box(min(s),max(s))
    __rmul__=__mul__
    def __truediv__(x,y):
        y=box(y)
        require(y.l*y.r>0)
        return x*Box(1/y.r,1/y.l)
    def __rtruediv__(x,y):return box(y)/x
def box(t):return t if isinstance(t,Box) else Box(t)
S=10**42
a=isqrt(3*S*S)
root=Box(F(a,S),F(a+1,S))
def roundout(t):
    return Box(F(t.l*S//1,S),F(-((-t.r*S)//1),S))
def E(t):
    # exp(-t), t>=0. Reduce to [0,1], then bracket using consecutive
    # odd and even Taylor sums, rounding out after every squaring.
    t=box(t)
    require(t.l>=0)
    k=0
    while t.r>1:t=t/2;k+=1
    def partial(z,n):
        y=F(1)
        for i in range(n,0,-1):y=1-y*z/i
        return y
    y=roundout(Box(partial(t.r,39),partial(t.l,40)))
    for j in range(k):y=roundout(y*y)
    return y
def W(z):
    l=box(z)/3
    return (1-2/root+2/root*E(root*l)-F(11,6)*E(13*l/4)+F(5,6)*E(19*l/4))/l
def mixed(t):
    return (W(F(t))+W(64*F(t)))/2
def check_bracket(fun,x,y,sign):
    require((sign*fun(x)).l>0 and (sign*fun(y)).r<0)
    print('PASS',fun.__name__,x,y,'+ to -' if sign==1 else '- to +')
if __name__=='__main__':
    require(W(1).l>F('.13') and W(5).r<F('-.058'))
    for t,margin in [(1,'.13'),(5,'.058')]:
        require((F(55*t,96)+F(3,t))/63<F(margin))
    print('PASS margins for every n with ratio 64')
    check_bracket(W,'2.72748892456','2.72748892458',1)
    check_bracket(mixed,'.04981566326','.04981566327',1)
    check_bracket(mixed,'.12835979623','.12835979624',-1)
    check_bracket(mixed,'2.68104423727','2.68104423728',1)
    # Single pole z=3, l=1. Lower bound Delta by D2-m/2.
    slope=(E(root)-1)/root
    nextleft=F(7,6)*E(F(13,4))-F(1,6)*E(F(19,4))
    w2=nextleft-1-3*slope
    D2=E(2)-1-2*slope
    t=F('.012')
    require((-W(3)).l>t and (2*w2/3).l>t)
    require((D2-E(2)/2).l>t and (F('.09')*E(2)).l>t)
    print('PASS z=3, A=.09, t>.012 for the three-weight update')
    phi=2*(root-F(5,4))/3-1+2*E(1/root)-2*E(F(13,12))/(1+E(F(1,2)))
    def L(i):return F(3*i,2)*(1+E(F(i,3)))-9*(1-E(F(i,3)))
    hold=(L(2)+E(F(2,3))*L(1))/(9*(1-E(1)))
    for v,lo,hi in [(phi,'.02277310','.02277311'),(hold,'.03042864','.03042865'),
                    (100*(1-phi/hold),'25.1589','25.1590')]:
        require(F(lo)<v.l and v.r<F(hi))
        print('PASS strict bounds',lo,hi)
