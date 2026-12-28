"""Exact rational cross-checks for CollarReview130 and Info130.
Uses old analytic and physical input boxes. No trajectories or station assumptions
are certified by the finite stress tests.
"""
from fractions import Fraction as Q
from math import factorial,comb
from random import Random
if not __debug__: raise RuntimeError('Enable assertions')
two=Q(2)
eta=two**-78
delta=eta**2/8
R=1+delta
h=1-1/R
Ahi=Q(2)*(Q(22,7))**2
assert Ahi<20 and Ahi>Q(196,10)
assert Q(11,10)*Ahi*eta+two**-77 < 3*two**-75
assert 2**13*Ahi*eta*Q(11,10)<3*two**-58
assert two**13*Ahi*eta<two**-60
assert 2**74*eta==Q(1,16) and 2**169*delta/4==256
assert 117020*1500==30000*5851
assert 117020-1-30000==87019 and 117020-1-60000==57019
assert 117020-10==117010
assert Q(4,1024)+4*2**200*two**(-4096)<Q('.004')
assert 57344*(1+2**200)*8<2**4096
# Closed sums after b=11,12 and at most 13 total differentiations.
assert 20*10**44*delta*31/18 < Q('0.048')
def amp(j):
    if j==15:return Q(10)**113
    if j<=20:return Q(10)**(60+6*j)
    if j<=29:return Q(10)**(98+13*j)
    return 10**(301+13*j)+Q(10)**(-700+44*j)+factorial(j)*Q(10)**(-3500+44*j)
for b,i,tol in [(11,0,'3e-70'),(11,1,'8e-22'),(11,2,'2e27'),(12,0,'3e-45'),(12,1,'6200')]:
    def term(j):
        return 2*20**j*amp(j)*delta**(j-b-i)/(factorial(j-b-i)*10**(33*(b-11)))
    # In q the factor 1/(j-1)! precedes the derivative. W has 1/(j-12)!.
    def price(j):
        return term(j)*(Q(factorial(j-b),factorial(j-1)) if b==11 else Q(1))
    assert sum(price(j) for j in range(15,34))+2*price(34)<Q(tol)
print("PASS 292 exponent changes, jump errors and endpoint rates")
# Price129. Use the upper estimate exp(11s) <= 1/(1-11s).
s=two**-236
L,U=Q('.7527'),Q('.7528')
lo=Q('6.3262e28')/(11*4503063781)
hi=Q('6.3266e28')/((1-11*s)*11*4503063779)
assert hi/lo<1+Q('0.000064')
assert hi*s**10/(1-U)**2<Q('7.76e-692')
assert hi*s**11/(12*(1-U)**2)<Q('1e-760')
assert 2*(10**693+1)*Q('7.76e-692')<156
assert Q('.0103')-156*Q('.000064')-Q('1e-755')>Q('.0002')
assert Q('.35')*500*(1-Q(1,16*6))**2>160
assert 2*Q('.665')*sum(range(500))/10**10<Q('.00007')
assert Q(504,2)*(Q('.665')+Q('.0001')+Q('.546'))<306
distance=11292565130734167556778052681891166502-250
assert 1+64*distance*s/10**6<Q('1.00001')
# exp(-20)<10^-8 by a finite sum.
assert sum(Q(20)**j/factorial(j) for j in range(21))>10**8
lower=lo*s**10*(1-Q('2e-5'))**11*(1-Q('1e-8'))/Q('1.00001')
assert lower*sum((j+1)*L**j for j in range(65))>Q('7.7e-692')
assert 2*Q('7.7e-692')*(2*10**693-200)>307
assert Q('.16')/Q('.06')/4<Q('.99')
print("PASS 293 endpoint integral, folded sum, quadrature and Poisson contradiction")
# 294-295, finite algebra at separated modes and both endpoints of the test.
a0=Q('.664224')
assert 2*Q('.16788')+a0<1 and 2*Q('.00018')<Q('.019')**2
cases=0
for j in (1000,1002,1998):
    for m in (2,3,4,5,8):
        C=1+Q(577,j+249)
        u=(C/(a0*(1-Q(1,m)))-1)/2
        # Degree-499 even polynomial with the constant a0 and arbitrary allowed low modes.
        p={-499:a0/9,-4:a0/7,0:a0,4:a0/7,499:a0/9}
        out={}
        for t in range(1-m,m):
            gain=(1-Q(abs(t),m))*((1+u)*(-1 if t%2 else 1)-u)
            for l,x in p.items():
                assert j*t+l not in out
                out[j*t+l]=gain*x
        assert u>0 and out[j]==-C and all(out[l]==x for l,x in p.items())
        cases+=1
for r in (Q(1,1000),Q(19,20),Q(9999,10000)):
    for m in (1,2,21,101):
        D=1+Q(577,249+m)
        t=(D+r**m*a0)*(1-r*r)/(1-r**(2*m))
        err=[-t*r**k for k in reversed(range(m))]
        x=a0
        for e in err:x=r*x+e
        assert x==-D and sum(e**2 for e in err)>1-r*r
print("PASS 294-295 separated bands",cases,"and 12 finite optimal controls")
# Geometry of both harmonic barriers, using pi > 3.14.
pi0=Q('3.14')
a=eta*(1-eta)
assert (1-3*eta**2/8)**2+a*a<R*R
assert a+3*eta**2/8<eta
assert R**2-1+eta**2/2<Q('.751')*eta**2
w=Q('.249')*eta**2
assert (w+eta**4/64)/(w-3*eta**3)<Q('1.001')
assert 2*Q('1.001')/pi0<Q('.64')
assert Q('.015')+Q('.64')*43/16==Q('1.735')<Q('1.74')
assert Q(5,8)*(5+2/pi0*(1/Q('.975')+1/Q('.108')))<8
assert (1-eta**2/2)**2+(Q('.975')*eta)**2<1
assert Q(1,25)+Q('.975')**2<1
assert R**2-(1-eta**2/4)**2<(Q('.867')*eta)**2
assert 203*(1-delta/2)>Q('202.5')
assert 128*(1-delta/2)>127 and 2-delta>Q('1.99')
assert 2*Q('1.75')-2*Q('1.99')<Q('-.4')
assert 2**159*eta==128*2**74
assert (1-2*delta)==1-eta**2/4
print("PASS 301, 303, 306, angular barriers, monotonicity start and monomial range")
# 310+ Fourier variant.
L=(Q(7,4)-eta)/delta
N=(Q(7,4)+eta)/delta
assert all(v.denominator==1 for v in (L,N,4*L*eta))
assert L*(1-8*eta)>(1-10*eta)*N
assert 4*L*eta>100 and (1-delta/2)*(Q(7,4)+eta)>Q('1.75')+Q('.99')*eta
assert 10**30*factorial(11)*2**11 < 10**31*11*4503063779
assert 10**30*delta**12 < 132*4503063779
assert 2**160*(R-1)==2 and two**-160<h<two**-159
assert 199*2**152*eta==199*2**74
assert (199*2**152+2)*delta<Q('1.56')
assert (2+Q(4,272))**15<2**16
assert 24*274<27*(274-21)
assert 2*384*4**2<(2**7)**2
assert 1000+2**23<2**24
assert 160*Q('.694')<112 and sum(Q('.694')**j/factorial(j) for j in range(8))>2
print("PASS 310, dimension, shift, quadrature and energy constants")
# Stress test both signs and both ends. Toy rational radius so exponential
# weights do not generate millions of digits. No physical data inferred.
rng=Random(694693)
def rho(k):return Q(k-21,k+3)
def E(y,K):
    return sum(min(0,y[l]-rho(l)*y[l-2])**2/(1-rho(l)**2) for l in range(252,K+3))
trials=0
from collections import defaultdict
for K in (272,273,274,275,543,544,545,547,610):
    for model in range(5):
        z=defaultdict(int)
        p=defaultdict(int)
        for j in range(272,K+1):
            p[j]=[int(j==K),int(j==272),1,(-1)**j,rng.randint(-4,4)][model]
            z[j]=(-1)**j*j*p[j]
        F=max(E(z,K),E({l:-z[l] for l in range(250,K+3)},K))
        for i in range(272,K+1):
            assert z[i]**2<=F
            prod=Q(1)
            s0=Q()
            for j in range(i+2,K+3,2):
                prod/=rho(j)
                assert prod<=Q(j,i)**14
                s0-=(z[j]-rho(j)*z[j-2])*prod
            assert s0==z[i]
        for R0 in [Q(101,100),Q(5,4)]:
            h0=1-1/R0
            b=sum(R0**j*abs(p[j]) for j in range(272,K+1))
            assert 2**48*R0**(2*K)*F >= b*b*(K*h0)**3
        trials+=1
print("PASS forward inequalities and backward recovery on",trials,"rational examples")

