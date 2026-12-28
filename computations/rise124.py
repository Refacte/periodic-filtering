"""Two late anchors and one-sided excursion. No physical jump input is certified here."""
from tilt124 import B, ctx, e, p, T, S, phi, q, bounds, comb, lru_cache
if not __debug__: raise RuntimeError
ctx.dps=100
@lru_cache(None)
def gap(m,i):
    # Unique crossing of the normalized densities in the open interval.
    t=((phi(m)/phi(i)*p(i)/p(m)).log()/(m-i)).exp()-1
    assert 0<t<B('.1')
    def C(j):
        return (1-sum(comb(j,l)*t**l for l in range(11))/(1+t)**j)/p(j)
    v=C(m)-C(i)
    assert 0<v<1
    return v
def run():
    assert B('.7352')*phi(247)>90 and -B('1.1792')*phi(248)>-153
    assert B('26.58')*227*226/(247*248)-bounds(248)[0]>-B('1.182')
    assert -B('1.182')*phi(248)>-153
    assert B('29.1055')*227*226/(247*246)-bounds(247)[0]>B('.735')
    assert B('.735')*phi(247)>90
    assert p(247)>B('.998') and e(247)<1638 and 248*10<237*11
    assert 600*T(598)<B('.0001') and e(598)<B('.0001')
    assert bounds(600)[1]<B('.01')
    C=lambda m:B(m)*(m-1)/((m-11)*(m-12))
    assert (C(600)/C(602)-1).sqrt()/2<B('.006')
    assert 1+S*10**31*B('6.36')*B('.006')<407
    assert B('.99')*phi(600)-154>S*10**31*B('7.60')+B('1.4')*1700
    for E,V in [('0','6.36'),('.1','2.91'),('.15','1.18')]:
        out=[]
        for m in range(249,600):
            i=m-2
            r=p(m)/p(i)
            a=(153+407*((m-249)//2))*(r-1)
            c=(e(m)**2+(r*e(i))**2).sqrt()
            d=S*10**31*p(m)*gap(m,i)
            val=a+B(E)*c+B(V)*d
            assert val<407
            out.append((val,m))
        v,m=max(out,key=lambda t:float(t[0]))
        assert all(v>x for x,j in out if j!=m) and m==249
        v=v.upper()
        print('step',E,V,'maximum',v.str(10),'at',m)
    for E,V in [('0','7.60'),('.5','6.73'),('1','5.69'),('1.25','4.99'),('1.4','1.78')]:
        out=[]
        for m in range(249,600):
            i=248-m%2
            g=B(90 if i==247 else -153)/p(i)+q(m)/p(m)
            c=((e(i)/p(i))**2+(e(m)/p(m))**2).sqrt()
            d=S*10**31*gap(m,i)
            cost=(g-B(E)*c)/d
            assert cost>B(V)
            out.append((cost,m))
        v,m=min(out,key=lambda t:float(t[0]))
        assert all(v<x for x,j in out if j!=m)
        v=v.lower()
        print('sign',E,V,'minimum allowed ratio',v.str(10),'at',m)
    for i,z in [(247,B(90)),(248,-B(153))]:
        for m in range(i+2,600,2):
            n=(m-i)//2
            assert q(m)+z>453*n and q(m)+z>1630*B(n).sqrt()
        assert B('.99')*phi(600)-153>1630*600
    print('PASS remaining increments from 249, uniform 453 or negative-part energy norm 1630')
if __name__=='__main__':run()
