"""Fixed-fold feedback and absolute residual propagation for Section 899."""
from flint import arb as B,ctx
from math import factorial
assert __debug__
ctx.prec=272
J,M,K=2450,21000,543
r=B(1)/4096
a=2*B.pi()**2
b=B('4503063779')
p=(B(M)/J)**571
assert p<B('5.935e532')
assert B('20.9')*B('1.24')+B('22.5')*B('.052')<28 and B('22.5')*B('.0015')<B('.04')
assert B('1.9')*B('1.24')+B('4.6')*B('.052')+B('1.4')*B('.013')<3
assert B('4.6')*B('.0015')+B('1.4')*B('.0001')<B('.01')
assert B('1.24')*r<B('.00031')
assert B('1.187')/B(J-B('2.02')).sqrt()<B('.024')
assert B('1.155')/B(M-B('2.02')).sqrt()<B('.008')
assert B('.70')*(B('.024')/B('.03251'))**642 < B('1e-70')/J
assert B('.09')*(B('.008')/B('.01554'))**642 < B('1e-70')/M
assert (1+B('.49')*B('.008'))/(1-B('.49')*B('.008'))<B('1.01')
assert B(1)/(2*(1-r))<B('1.001') and r**2*542*541/a**2<B('.000045')
assert (1+B('.000045'))*B('1.001')+B('1e-660')<B('1.00105')
assert 2*B('1.00105')/(1-1/B(4095))<B('2.01')
assert r*543/a<B('.007')
assert r**230*factorial(229)*4503063781/a**230<B('1e-675')
assert B('.155')*(r/B('.2'))**230/B('.2')<B('1e-669')
assert a<B('19.7392089')
assert B('1.156e-29')*(B(M)/J)**23<B('3.4e-8')
print('PASS derivative box changes and prescribed position')
R=B('1.4e10')
u=B('1e-34')
delta=B('3e-8')
assert R*(B('1e-76')+B(2)**(-229)*10**12+B('1e-57')+B('1.6e16')*u)<delta
assert R/(1-delta)<B('1.5e10')
assert B('.501')*R*(B(2)**(-229)+delta/(1-delta))<220
L=544*B('1.5e10')
assert L*(B('4e-48')+B('1e-55'))<B('3.27e-35')
D=B('4.879e-684')
assert 18*p*B('.7')*M*(B('1.155')/(B('.03248')*B(M).sqrt()))**2002<D
v=2*D*L
assert v<B('8e-671') and 220+88220*v/(1-v)<221
print('PASS lower inverse, correction and feedback')
w=(a*4096)**K/(factorial(K-1)*b)
assert w<B('1.03713e1407')
assert 9*(4+2*(M-J))==333936
assert 1/(1-(B(522)/546)**2)<K
for d,order,eg,ex,ed in [(28,1427,'1.384e-8','7.91e-8','1.101e-6'),(5,1448,'5e-30','2.86e-29','4e-28')]:
    Dstar=9*(B(M)/J)**(K+d)*B('.2')*M*(B('1.155')/(B('.015536')*B(M).sqrt()))**6752
    u=B(10)**(-order)
    t=333936*u+Dstar
    assert t>u and p*B(10)**(-order-533)<u
    G=w*((77000000+B('4.008'))*u+88221*t)
    X=G*(K-1)*(K-2)/(226*227)
    debit=2*B(136).sqrt()*G/(1-(B(522)/546)**2).sqrt()
    print('d',d,'orders',order,'errors',*[x.str(9) for x in (G,X,debit)])
    assert G<B(eg) and X<B(ex) and debit<B(ed)
print('PASS sufficient residual tolerances, no measured order-543 solve')
