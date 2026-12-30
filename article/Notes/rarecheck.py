"""Independent comparisons for Theorems 24--27. Run with python-flint and assertions enabled."""
from fractions import Fraction as Q
from flint import arb,ctx
from Binary import binary
if not __debug__:raise RuntimeError('assertions required')

def ball(x):
    return arb(x.numerator)/x.denominator

def phase(v,n):
    # Formula (7) two cells beyond the final reading.
    y=arb(0)
    for i in range(n+1):
        y=(1+v+y*y)/2
    assert y>4
    return (y/2).log()/4+arb(0,((1+(1+v)/(y*y)).log()/4).upper())

def invert(xi,n,b,g,coarse=False):
    def diff(x):
        v=xi*(-ball(x)*g).exp()
        return phase(v,n)-b
    l=Q(-2 if coarse else -400)
    r=-l
    assert diff(l)>0 and diff(r)<0
    for j in range(47):
        t=(l+r)/2
        m=diff(t)
        if m>0:l=t
        elif m<0:r=t
        else:raise ArithmeticError('increase precision')
    return l,r

def check(n,bits):
    p=Q(1,2**bits)
    ctx.prec=bits+2*n+170
    lo,hi=binary(n,p,4*bits+2*n+100)
    lower,upper=(ball((p*(1-p)-v)/p**2) for v in (hi,lo))
    assert lower>0
    xi=lower.union(upper)
    t=ball(p)
    a=-t.log()
    assert a>=16
    h=0
    while h<n-2 and a>=4*2**(h+1):h+=1
    assert a>=4*2**h and (h==n-2 or a<4*2**(h+1))
    r=t.sqrt()
    b0=a-arb(4).log()
    b=b0
    for j in range(h):
        b-=2**j*r
        r=(2*t*r).sqrt()
    u,v=invert(xi,n,b,t)
    assert -400<u<v<400
    out=[bits,n,h,float(xi.mid()),u*10**6//1,-((-v)*10**6//1)]
    if n==2:assert Q(19,10)<u<v<Q(21,10)
    if n==3:
        l,r=invert(xi,n,b0,t.sqrt(),True)
        assert Q(-51,100)<l<r<Q(-49,100)
        out+=[l*10**6//1,-((-r)*10**6//1)]
    print(*out,flush=True)

def run():
    print('bits n h gap/p^2 (display) lower and upper for 10^6 log(xi/Z)/p. Extra pair for n=3 uses Z0, sqrt p.')
    count=0
    for bits in [24,46,47,92,93,184,185,256]:
        j=0
        while bits*0.693147>4*2**(j+1):j+=1
        for n in sorted({2,3,4,5,6,j+2,j+3,j+4,10,14,21,39,73}):
            check(n,bits)
            count+=1
    print('PASS',count,'directed escape comparisons including eight singleton and eight uncorrected sharpness checks')

if __name__=='__main__':run()
