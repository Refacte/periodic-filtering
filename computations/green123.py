"""Certified parity differences, exact evaluation costs and weighted norm bounds.
Run with Python 3.12, python-flint 0.9.0 and assertions enabled.
The stored signed enclosures must be valid. This does not evaluate the physical tail.
"""
from project122 import B,ctx,bounds,ff
from pathlib import Path
if not __debug__:raise RuntimeError
ctx.dps=96
F=2*ff(246,10)
def phi(m):return B(ff(m,11))/F
def q(m):return bounds(m)[0]*phi(m)
def seeds():
    d={}
    for l in Path('allorders122.log').read_text().splitlines():
        if not l[0].isdigit():continue
        n=int(l.split()[0]);m=n-2
        if not 227<=m<=245:continue
        assert m not in d
        x=B(l.split(' ',1)[1].rsplit(' ',1)[0])
        d[m]=(x*(227*226)/(m*(m-1))-bounds(m)[0])*phi(m)
    assert list(d)==list(range(227,246))
    return d
def weights(m):
    if m<246:return B(0)
    return (B(m)/246)**(B(421)/50)/phi(m)**2
def certify(d):
    assert bounds(600)[1]<B('.01')
    assert all(d[j]>0 for j in [243,244])
    for j in [243,244]:
        m0=j+18
        m1=j+36
        def margin(m):return q(m)+d[j]
        val=margin(m0)/3
        lim=margin(m1)/18
        assert val>1491 and lim>407
        for m in range(j+2,600,2):
            n=(m-j)//2
            a=margin(m)
            if m!=m0:assert a>val*B(n).sqrt()
            if m!=m1:assert a>lim*n
        assert B('.99')*phi(600)/600>val and val>lim
        print('anchor',j,d[j].str(8),'l2',m0,val.str(10),'sup',m1,lim.str(10))
        if j==243:
            assert B('1491.807')<val<B('1491.809')
            assert B('407.884')<lim<B('407.886')
        else:
            assert 1533<val<1534 and 419<lim<420
    for m in range(229,245):assert -10<d[m]-d[m-2]<0
    assert -2<d[244]-d[242]<-1
    print('PASS all sixteen known differences negative and smaller than ten in modulus')
    print('last input',d[245].str(8), 'last difference', (d[245]-d[243]).str(8))
def optimal(d):
    lam=B(6109)/10**6
    seed=B(0)
    total=B(0)
    cost=B(0)
    for j in (243,244):
        M=1200-(j%2)
        v=weights(M)
        S=v*M/24
        T=v*M*M/528+S
        assert T<lam/2
        lo=B(0)
        hi=2*S
        steps=[]
        for m in range(M,j,-2):
            a=weights(m)
            assert hi+a<lam
            hi=lam*(hi+a)/(lam-hi-a)
            lo=lam*(lo+a)/(lam-lo-a)
            steps.append((m,lo.mid()))
        seed+=hi*d[j]**2
        z=d[j]
        for m,g in reversed(steps):
            r=(g*z.mid()/lam).mid()
            cost+=r*r
            z+=r
            total+=weights(m)*z**2
            if m==245:
                assert d[m].contains(z)
                # Test the original decimal X interval itself, avoiding any
                # possible overestimation from the change of normalization.
                x=(bounds(m)[0]+z/phi(m))*m*(m-1)/(227*226)
                assert B('30.494')<x<B('30.495')
                assert '247 [3e+1 +/- 5.03] +' in Path('allorders122.log').read_text().splitlines()
        print('parity',j,'edge load',hi.str(9),'M',M,'tail W',S.str(5),'tail first moment',T.str(5))
    assert lam*B('289.87')**2+seed<B('24.2469')**2
    assert cost<B('289.906')**2 and total>B('24.247')**2
    print('PASS sufficient 289.87, obstruction below 289.906 in the comparison class')
    print('upper radius',((B('24.2469')**2-seed)/lam).sqrt().str(11))
    print('counterexample cost',cost.sqrt().str(9),'norm lower',total.sqrt().str(10))
if __name__=='__main__':
    d=seeds()
    certify(d)
    optimal(d)
