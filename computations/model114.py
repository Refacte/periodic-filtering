"""Numerical experiments on truncated asymptotics only. Never evaluates physical B_n."""
from pathlib import Path
from math import pi,exp,lgamma,log
R=.202895118378028313
A=2*pi*pi
files=[20,28,34]
def inputs(j):
    return [(float(s[2]),float(s[3])) for row in Path(f'diag114-{j}.txt').read_text().splitlines()
            if (s:=row.split()) and s[0]=='amplitudes']
def score(n,pairs,C=.0485):
    # (-1)^n B_n approximate factorial part divided by C R^-n n^-1.5
    fac=1.0
    value=0.0
    for j,(ln,rp) in enumerate(pairs):
        value+=(-ln*(-1)**j-rp*(-1)**n)*fac/pi
        fac*=A/(n-2-j)
    return value*exp(lgamma(n-1)-(n-1)*log(A)+n*log(R)+1.5*log(n)-log(C))
def cross(row,C=.0485):
    return next(n for n in range(190,301) if score(n,row,C)>1)
def test():
    assert (8/5000**.5)**160*1e26*5000**2.5*1e27*(2*5000)**4*exp(39*pi)/(1-2**-73.5)<1e-18
    assert 1e42*(exp(-45*pi)/(1-exp(-72*pi))+exp(-66*pi)/(1-exp(-126*pi)))<1e-18
    print('DIAGNOSTIC only, no values at the tested physical orders')
    data=[inputs(k) for k in files]
    assert list(map(len,data))==files
    for x in data[:-1]:
        for a,b in zip(x,data[-1]):
            assert abs(a[0]/b[0]-1)<1e-6
    print('agreement in overlapping negative amplitudes within 1e-6 relative')
    print('term count, predicted first crossing on 190..300, ratios at orders 229 230 233 234')
    for j in (1,2,4,8,12,16,20,24,28,32,34):
        row=data[-1][:j]
        print(j,cross(row),*(format(score(n,row),'.8f') for n in (229,230,233,234)))
    for C in (.04,.042,.045,.04715,.0485,.05,.06,.1):
        print('C',C,'crossing',cross(data[-1],C))
    for n in (229,230,233,234):
        print('amplitude for equality at',n,format(score(n,data[-1],1),'.8f'))
if __name__=='__main__':test()
