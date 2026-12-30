"""Rational arithmetic for ConvexTail.md. The mesh divides arc lengths, not sample times."""
from fractions import Fraction as Q
from math import isqrt
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

def root(q):
    n=10**10
    v=isqrt(q.numerator*n*n//q.denominator)
    a,b=Q(v,n),Q(v+1,n)
    assert 0<=a and a*a<=q<b*b
    return a,b

def h(x):
    return 2*x-x*x

# Upper bound G for a terminal length.  A competing length >=G
# forces the next terminal and initial lengths below F and U.
for row in [
    ('.280','.151','.307','.60','.312'),
    ('.270','.187','.317','.82','.312'),
    ('.265','.204','.322','.95','.312'),
    ('.260','.220','.328','.95','.265')]:
    G,F,U,R,C = map(Q,row)
    assert h(G)+h(Q('.7'))>1
    assert h(G)+F*F>(1-F-G)/(1-F+G)
    assert (1-U)**2<h(G)
    for z in (0,U):
        r=1-root(z*z+h(F)+Q('.0017')+C*C)[1]
        assert R*r*(1-C)>F*(1-z)
print("PASS terminal comparisons")

# Lower constants for u, h(b)+d and 2-a+b.
d=Q(7,10000)
v=root(d)[0]
b=root(2*v+d)[0]
u,B,H=map(Q,('.237675','.410183','1.258'))
assert b>Q('.23') and (1-b)**2<Q('.75')
assert b*(1+v)>u and h(b)+d>B and 1+v+b>H

# If ell <= J, then (1-k*ell)/(1-(k-2)*ell) >= R.
for j,k,r in [('.13',4,'.60'),('.07',4,'.82'),('.02',4,'.95'),('.02',6,'.95')]:
    j=Q(j)
    assert 1-k*j>Q(r)*(1-(k-2)*j)>0

# Upper limit on the terminal length on cell s+1, allowed loss,
# and closed intervals [left,right] for the terminal length on cell s.
count=0
cursor=Q(0)
for cap,loss,grid in [
    ('.312','.52','0 .05 .10 .13 .15 .17 .18 .19 .195 .20 .2025 .205'),
    ('.280','.13','.205 .215 .22 .225'),
    ('.270','.07','.225 .23 .234 .236 .237 .238'),
    ('.260','.02','.238 .24 .242 .243 .244 .2445')]:
    C,J=map(Q,(cap,loss))
    ends=[Q(x) for x in grid.split()]
    margins=[]
    for lo,hi in zip(ends,ends[1:]):
        assert cursor==lo<hi<=Q('.2445')
        cursor=hi
        m=u/(1-lo)
        T=1-root(B+lo*lo)[0]
        assert 0<m<T<1
        A=m/T
        L=3*(1-A)/(1+m-hi+A*H)
        assert 0<L<J<Q('.60')
        r=1-root(T*T+h(hi)+C*C)[1]
        assert r>0
        Z=(1-5*L/3)/(1-L*(2+m-hi)/3)
        gap=Z*r*(1-C)-hi*(1-m)
        assert gap>Q('.0002')
        count+=1
        margins.append(gap)
    print("PASS cap",cap,"intervals",len(margins),"margin",float(min(margins)))
assert count==24 and cursor==Q('.2445')
e=Q('.2445')
assert u/(1-e)>1-root(B+e*e)[0]
print("PASS upper constant",d)

# Opposite direction. Enough to check one explicit equal-mass example
# and strict bounds in the prescribed-masses limit.
E,A,eps=Q(30),Q(30000000000),Q('1e-9')
assert 1/eps==A/E
def expneg(x):
    v=p=Q(1)
    for k in range(1,101):
        p*=x/k
        v+=p
    return 1/v
R=P=Q('1.0001')
m=Q('.99999')
D,c,U=Q('.000675'),Q('.001'),Q('.2355')
assert 1+A*expneg(E)/E**2<R and 1+A*expneg(2*E)<P
assert 1-4*eps>m and 1-10*eps>Q('.999')*P
assert (1+E*Q('.9'))*expneg(E*Q('.9'))<Q('.005')
assert (R+P/4+c)*E**2/(A*Q('.995'))<Q('1e-7')
alpha,b=Q('.025985'),Q('.22945')
assert D+2*Q('1e-7')<alpha**2 and h(alpha)+2*D<b*b
y=alpha/(1+alpha)*(R+c-U/2-(1-alpha)*m/2)
assert y>0 and b*(P+2*y/(1-b))<U
G,E0,F=Q('.260'),Q('.251'),Q('.244')
t0,t1=Q('.311'),Q('.319')
assert (1-t0)**2>h(b)+D+G**2 and U<m*t1*(1-G)
assert m*(1-E0)*(1-root(h(b)+D+E0**2)[1])>U
assert D<E0**2 and h(E0)+h(Q('.7'))>1
L=E0/(1-F)
assert 0<L<1 and L/(1+L)<t0
assert h(E0)+F**2>(1-L+L*t0)**2-t0*t0
u0,u1=Q('.17'),Q('.27')
assert E0*(1-t1)>u0 and (1-u1)**2<t0*t0+h(E0)
for z in (u0,u1):
    r=1-root(z*z+h(F)+Q('.0017')+G*G)[1]
    assert Q('.999')*(1-G)*r>F*(1-z)
assert c*D/(1/eps+A/E)==Q('3.375e-16')
print("PASS lower constant",D,"normalized gap > 3.375e-16")
# Section 6. Keep the fourth power in the left recurrence.
H=Q('.0025')
assert H**4*10**10<Q(7,4) and Q('.52')*Q(7,4)==Q('.91')
assert Q('.51')*H*10+Q('1.02')*H**3*100*Q('.91')<Q('.013')
for lam,amp,slow in [(12,4000000,'.001'),(13,6000000,'.001'),(14,12000000,'.001'),
                    (25,2500000000,'1e-8'),(30,30000000000,'1e-9'),(40,10**12,'.001')]:
    den=(1-3*Q(slow))/2
    assert den>0 and Q(1,2)+Q(amp,lam**2)<10**10*den
    assert Q(1,2)+Q(amp,lam**2)*expneg(Q(lam))<10*den
assert (1+Q(1,4)+Q('.001'))/(Q('.995')*10**8)<Q('1e-7')
assert Q(1,2)+10**8<Q(10**10,2)
print('PASS only lag two, six banks and alternative prescribed masses')

