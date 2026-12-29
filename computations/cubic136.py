"""Price every analytic piece of the 3K transform. No sample generation.
The analytic inputs, including the reference at 4401, are inherited.
"""
from flint import arb,ctx
assert __debug__
ctx.prec=224
def B(s):return arb(str(s))
a0=B('.18');r=B('.55');J=B(2450);N=B(21000);k=B(270)
s=B('1.155');t=B('1.239');R=B('1.24');u=B('.511')
h=B('.199')
E=B(1).exp()
f=B('.33')
assert B('1.84')/(2*(1-B('.977')/4096))<1
assert a0*4096/(N*B('.977'))<B('.036')
assert r/N<B('.977')/4096
assert a0/r<f
assert s**2*6301 < N*R**2*u**2
assert s**2*4401 < N*R**2*B('.427')**2
conversion=4*9*B('1.001')*B('3e10')
for base,slots in [('.511',4402),('.427',4004)]:
    price=h*B(base)**slots*conversion*(N/J)**33
    assert price<B('1e-1235')
    print("reference correction at 21000, first new slot",slots,price.str(10))
assert s**2*4003 < t**2*N*u**2
assert u**2*E<1
assert 4003/N<B('.31')
assert 4003 < 18*k+1 and 18*N/60+1==6301
assert 12*N/80+1 <4003 and 10*N/100+1 <4003
assert B('4e13')*B('.2').exp()+conversion*h<B('1e15')
assert 12*5==60
for a,b,g,C in [(60,18,'.511',23400),(80,12,'.362',24010),(100,10,'.295',30010)]:
    ratio=(B(b)/a+2/N)
    assert ratio<B('.31') and s**2*ratio<t**2*B(g)**2
    assert B(g)**b<(-B(12)).exp()
    assert 300*(max(B(a),N/k)+1/k)<C
    assert B('1.03')*C*(f*N/a)**4<B('.32')*1914**4
    print("row",a,b,"upper spatial ratio and decay exponent",
          (s/t*ratio.sqrt()).str(10),(-b*B(g).log()).str(10))
assert B('1e-1235')*(4*1914/E).exp()<1
assert 2*(k+1)<B('1.03')**270
assert 1+1/k<B('1.004')<B('1.03')
assert B('1.03')*30010*B('.036')**4<B('.32')
assert E*f**3<B('.10')
assert 30010*(f/3)**4*(-B(4)).exp()<B('.10')
assert 2*(k+1)*B('1e15')*(100*k)*(100*k/J)**33<B(2)**270
assert B('1.004')**35<2
assert B('1.03')*30010*B('1e-6')<B('.04')
assert 5*B('.32')**270<(B(1)/3)**270
print("PASS reference, degree jumps, analytical increments, aliases and observation margins")
# Smaller measurement circles. Keep x = (.18/M)/D in the alias price.
for p,u,cap in [(B(5)/2,B('.1'),2600),(B(2),B('.01'),3170)]:
    alpha=u**(p-1)
    assert E*alpha*f**(p-1)<B('.10')
    for a,C,r0 in [(60,23400,'.036'),(80,24010,'.035'),(100,30010,'.028')]:
        assert a0*4096/(max(N,k*a)*B('.977'))<B(r0)
        assert B('1.03')*alpha*C*B(r0)**p<B('.32')
        assert B('1.03')*alpha*C*(f*N/a)**p<B('.32')*B(cap)**p
    assert B('1e-1235')*(p*cap/E).exp()<1
    worst=30010*alpha*(f*p/12)**p*(-p).exp()
    assert worst<B('.15')
    print("shrinkage and dynamic maximum",u.str(6),worst.str(10))
assert B('1.03')*30010*B('1e-5')<B('.32')
print("PASS both smaller circles with the stated absolute tolerances")
