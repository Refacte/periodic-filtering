"""Arithmetic for the fourteen-jet transfer and the actual leading constants."""
from jump125 import combine,charttests,R,ctx,K,L,P,N,H
from pathlib import Path
from math import factorial as fac,prod
import json
if not __debug__:raise ValueError
def budget():
    assert (N,H,P,L,K)==(5000,68,12,221,14)
    ctx.prec=350
    pi=R.pi()
    r=R(2)**-24
    w=(R('5.5')/R(N).sqrt())**(L+1)
    assert R(4)**(-N//10+4)<w
    assert 250*56*R(56).sqrt()*2*10**5*(R('5.025')/R(56).sqrt())**222<R('1e-27')
    trans=(pi*H).exp()*10**26*N**2*R(N).sqrt()*w*(2/r)**K/(1-R(2)**R('-94.5'))
    alias=r**-K*(pi*H).exp()*((-(P+1)*12*pi).exp()/(1-(-12*P*pi).exp())+
                                (-(P-1)*19*pi).exp()/(1-(-19*P*pi).exp()))
    err=(pi*H).exp()*r**-K*(10**4*R('4e-220')+10**6*2600*R(2600).sqrt()*R('1e-225'))
    print('finite transport, alias, forcing',trans.str(8),alias.str(8),err.str(8))
    assert trans+alias+err<R('1e-11')
    assert 200*10**(50*60)*fac(61)*3**61<10**3120
    assert trans<R('1.45e-13') and alias<R('1.21e-19') and err<R('1.15e-20')
    print('PASS transfer budget for degrees zero to fourteen')
def data():
    raw=Path('chart125.json').read_text()
    res=json.loads(Path('proj125.json').read_text())
    charttests(raw)
    l,t=combine(raw,res)
    pi=R.pi(); A=2*pi**2; b=R('4503063780.489','.004')
    F=2*prod(range(237,247))
    fixed=[line.split() for line in Path('diag114-34.txt').read_text().splitlines() if line.startswith('amplitudes ')]
    for sign in (-1,1):
        q=[]
        for j in range(15):
            a=-(-1)**j*l[j]-sign*t[j]
            assert a>0
            c=-(-1)**j*R(fixed[j][2])-sign*R(fixed[j][3])
            assert abs(a/c-1)<R('1e-6')
            if j<11:continue
            z=A**j*a/pi
            q.append(z/fac(j-1))
            print('parity',sign,'order',j,'p', (q[-1]/10**(j-11)).str(11),'tail', (z/(b*F)).str(11))
        assert all(6*10**28<q[i]/10**i<10**29 for i in range(4))
        assert R('6.3263e28')<q[0]<R('6.3265e28') and R('8.1257e29')<q[1]<R('8.1259e29')
        assert 37<fac(10)*q[0]/(b*F)<38
        assert R('5340.947')<fac(11)*q[1]/(b*F)<R('5340.949')
        assert fac(12)*q[2]/(b*F)<740000 and fac(13)*q[3]/(b*F)<10**8
    print('PASS orientations, differentiated coefficients and normalized constants')
if __name__=='__main__':
    budget()
    data()
