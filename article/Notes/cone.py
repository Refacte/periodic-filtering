"""Exact scalar checks for the comparison with the flat profile."""
if not __debug__: raise RuntimeError("Enable assertions")
from fractions import Fraction as Q
from math import isqrt
def root(q,side=1):
    n=10**12
    r=isqrt(q.numerator*n*n//q.denominator)
    assert r*r<=q*n*n<(r+1)**2
    return Q(r+int(side>0),n)
def h(x):return 2*x-x*x
u,B,H=map(Q,('.23621','.40808','1.256'))
d=Q('.000684')
a=root(d,-1)
b=root(2*a+d,-1)
assert (1+a)*b>u and h(b)+d>B and 1+a+b>H
assert b>Q('.23')
end=Q('.234')
gaps=[]
for j in range(2340):
    p=Q(j,10000)
    v=Q(j+1,10000)
    T=1-root(B+p*p,-1)
    m=u/(1-p)
    A=m/T
    L=3*(1-A)/(1+m-v+A*H)
    assert 0<m<T and 0<L<Q('.55')
    C=Q('.312')
    assert 1-2*L>0 or 1-4*L<Q('.60')*(1-2*L)
    if (1-4*L)>Q('.60')*(1-2*L):C=Q('.28')
    if (1-4*L)>Q('.82')*(1-2*L):C=Q('.27')
    r=1-root(T*T+h(v)+C*C)
    assert r>0
    gap=(1-5*L/3)*r*(1-C)-v*(1-m)*(1-(2+m-v)*L/3)
    gaps.append(gap)
assert min(gaps)>Q('.00018')
print("PASS 2340 intervals, minimum exclusion exceeds .00018")
a0=Q('.234')
T=1-root(B+a0*a0,-1)
A=u/(T*(1-a0))
assert T<Q('.325') and u/(1-a0)>Q('.30')
assert 3*(1-A)/(1+Q('.30')-Q('.249')+A*H)<Q('.05')
# All following terminating decimals are parsed as rationals.
assert (Q('.23621')*(Q('1.256')+1+Q('.30')-Q('.249')))/3 > Q('.30')*(Q('.315')+Q('.766')*Q('.37'))
assert Q('.249')/(1-Q('.325')) < Q('.37')
assert Q('.315')/(1-Q('.249')) < Q('.43')
assert 1-2*Q('.05')/(1-Q('.35')) > Q('.82')
assert Q('.94')**2+Q('.312')**2<1 and Q('.94')*Q('.82')>Q('.27')
assert Q('.96')**2+Q('.27')**2 < 1
assert Q('.96')*Q('.82') > Q('.27')
assert Q('.05')/(1-Q('.30')) < Q('.072')
assert Q('.072')*(2+1+Q('.27'))/(3-Q('.072')*5) < Q('.10')
assert Q('.365')**2+Q('.36')-Q('.18')**2+Q('.27')**2 < (1-Q('1.10')*Q('.18')*(1-Q('.11'))/Q('.73'))**2
assert Q('.18')*(1-Q('.365'))>Q('.11')
assert Q('1.10')*Q('.27')*(1-Q('.11'))/Q('.73') < Q('.365')
assert (2+Q('.365')-Q('.18')-Q('.11')+Q('.27'))/(3-Q('.072')*(4+Q('.365')-Q('.18'))) < Q('.90')
assert (2+Q('.365')-Q('.18')-Q('.30')+Q('.249'))/(3-Q('.05')*(4+Q('.365')-Q('.18'))) < Q('.77')
assert Q('.640')/Q('1.365') < Q('.470')
assert (2-Q('.18')-Q('.245'))/Q('1.365') < Q('1.154')
assert Q('.525')/Q('1.365') < Q('.385')
assert Q('.635')+Q('.73')*(2-Q('.27')-Q('.255'))/Q('1.67')>Q('1.27')
assert Q('.675')+Q('.73')*(2-Q('.249')-Q('.255'))/Q('1.67')>Q('1.32')
assert Q('.27')+Q('.73')*(Q('.27')+Q('.255'))/Q('1.365')<Q('.551')
assert Q('.255')-Q('.73')*(Q('.11')+Q('.22'))/Q('1.67')<Q('.141')
assert Q('.82')*(Q('.325')+Q('.315'))/Q('1.365')-Q('.245')<Q('.141')
assert Q('.249')*Q('.70')*Q('.77')<Q('.135')
assert Q('.27')*Q('.89')*Q('.90')/Q('.80')<Q('.271')
assert Q('1.32')-Q('.141')*Q('.43')-Q('.135')/Q('.30')>Q('1.4')*Q('.551')
assert Q('1.27')-Q('.141')*Q('1.50')>Q('1.90')*Q('.551')
assert Q('.30')*Q('1.40')*Q('1.90')>Q('.79')
assert Q('1.27')-Q('.141')*Q('1.50')-Q('.271')/Q('.79')>Q('1.26')*Q('.551')
assert (Q('.470')*Q('1.50')+Q('1.154'))/Q('1.26')<Q('1.50')
assert Q('1.26')*4/5>1
assert Q('.30')*Q('.20')*Q('1.26')**3/4>Q('.025')
print("PASS initial gap, local shape bounds, coefficients and growth")
H=Q('.0025')
assert Q('.51')*H*600 == Q('.765')
assert Q('1.02')*H**3*600**2 == Q('.0057375')
assert Q('.765')+Q('.0057375')*Q('2.5') < Q('.91')
print("PASS lag-two comparison barrier")
