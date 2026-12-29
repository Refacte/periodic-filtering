"""Two grouped chart certificates at M = 21000. Run with assertions enabled.
The stationary sign and the measured residuals are separate questions.
"""
from flint import arb as B, ctx
from hashlib import sha256
from pathlib import Path
from inspect import getsource
from math import factorial
import wide118 as w, sector133 as s
assert __debug__
assert sha256(Path('sector133.py').read_bytes()).hexdigest()=='063c3e8f66b7af4870904d20a997c9441c96d7af480732120d20c78d42f25e02'
# As in reach133, drop only lower slack floors. Require positivity.
orig=getsource(w.chart)
assert orig.count("mindet>R('.005')")==orig.count("minratio>R('.54')")==1
orig=orig.replace("mindet>R('.005')","mindet>0").replace("minratio>R('.54')","minratio>0")
def grouped(a,L,D,R):
    u=getsource(s.run)
    assert u.count('2001')==u.count('code=inspect.getsource(w.chart)')==u.count('S=1<<768')==1
    u=u.replace('2001','Lnew').replace('code=inspect.getsource(w.chart)','code=orig').replace('S=1<<768','S=1<<256')
    ns={**vars(s),'orig':orig,'Lnew':L}
    rates=getsource(s.rates)
    assert rates.count('assert den>0,n')==1
    # A failed sector test loses all four improvements in that row.
    # Use the global bounds through the componentwise minimum.
    assert B('+inf')>B(10)**100
    rates=rates.replace('assert den>0,n',"if not den>0:return [B('+inf')]*4")
    exec(rates,ns)
    exec(u,ns)
    caps=[]
    for first in range(0,96,12):
        c=ns['run'](a,D,R,first,96)
        caps.append(c.upper())
        print('chart sector',L,first,first+12,c.str(9),flush=True)
    return max(caps)
J,M=2450,21000
rows=[
    # L, K, D, R, C, t, d, rho, gap, alias-only increment
    (2351,361,'.00264','.03004','.21','.213','.03001','.27',500,'1e-556'),
    (4401,543,'.001410','.02223','.152','.156','.02220','.36',1500,'1e-295')]
def cert(row):
    ctx.prec=272
    L,K=row[:2]
    D,R,C,t,d,rho,gap,alias=map(B,row[2:])
    r=B(1)/4096
    x=r*J/M
    a=2*B.pi()**2
    b=B('4503063779')
    assert C/(1-x/D)<t
    h=x/(1-x)
    u=B('.0012')
    v=(1-2*(1-u).log())/(1-2*h)
    assert (d*d+h)*v*(h*v).exp()<u
    assert (d*d+h)*2*(h*v).exp()/((1-u)*(1-2*h))<B('.0024')
    assert d/(1-u).sqrt()<R
    assert B('1.06')**2*(1+2*t).exp()*(B('3.8')+t)*B('1.03')<26
    assert 2*(B('2.8')*t+(1+t)*t)<26
    assert B('1.155')/(d*B(M).sqrt())<rho
    assert B('1.155')/B(M-B('2.02')).sqrt()<B('.008')
    assert t*(B('.008')/R)**642<B('1e-200')/M
    beta=(L-1)//2-543-33
    assert beta*(M-gap)>gap*M and 52/(1-rho)<gap*B('.2')
    Q=B('.2')*M*(B('1.155')/(d*B(M).sqrt()))**(L+1)
    regular=B('.2')*M*(B('1.155')/(B('.03248')*B(M).sqrt()))**2002
    assert Q<regular
    assert 18*(B(M)/J)**(543+5)*regular<B('1e-704')
    assert 18*(B(M)/J)**571*regular<B('4.879e-684')
    # Scalar chart switch on the small alias disk, .977/4096
    assert B('.977')*r<D
    physical=C/(1-B('.977')*r/D)*(B('.015554')/R)**2002
    common=9*B('2e9')*4*physical
    assert common<B('1e-300')
    assert 2*common*B('1.5e10')<B('1e-285')
    assert 88008*common<alias
    print('PASS clocks, tubes and small-disk projection',L,(88008*common).str(9))
    for k in range(228,K+1):
        W=(a*4096)**k/(b*factorial(k-1))
        X=B((k-1)*(k-2))/(226*227)
        for d0,e0 in ([(5,1018)] if K==361 else [(5,1448),(28,1427)]):
            Dstar=9*(B(M)/J)**(k+d0)*Q
            exact=W*2*88008*Dstar/B('.81')*B('1.001')
            eps=B(10)**(-e0)
            post=W*((77000000+B('4.008'))*eps+88221*(333936*eps+Dstar))
            assert Dstar<B('1e-900')
            if K==361:
                assert exact<B('3.7e-7') and exact*X<B('9.32e-7')
                assert post<B('1.501e-7') and post*X<B('3.79e-7')
            elif d0==5:
                assert exact<B('7.58e-31') and exact*X<B('4.33e-30')
                assert post<B('6.14e-31') and post*X<B('3.51e-30')
            else:
                assert exact<B('2.19e-9') and exact*X<B('1.25e-8')
                assert post<B('1.193e-9') and post*X<B('6.82e-9')
            if k==K:
                mult=2*B((K-272+1)//2).sqrt()/(1-(B(K-21)/(K+3))**2).sqrt()
                print('L K transfer',L,K,d0)
                print('exact G X debit',*(x.str(9) for x in (exact,exact*X,exact*mult)))
                print('post G X debit',*(x.str(9) for x in (post,post*X,post*mult)))
                assert exact*mult<B('1.4e-5' if K==361 else ('6.03e-29' if d0==5 else '1.74e-7'))
                assert post*mult<B('5.64e-6' if K==361 else ('4.89e-29' if d0==5 else '9.49e-8'))
    print('PASS exact and post for all orders to',K)
if __name__=='__main__':
    w.inputs()
    a=w.seed()
    for row in rows:
        L,K,D,R,C=row[:5]
        assert grouped(a,L,D,R)<B(C)
    for row in rows:cert(row)
    print('PASS conditional bounds, no signs inferred')

