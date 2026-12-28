"""Local denominators for the quantitative continuation. Uses Arb and cycle104."""
from cycle104 import roots, zeta, B, S, ctx, need, cycle, det, rows, multiplier
a, _, _ = roots(130)
ctx.cap=9
t=S([0,1])
u=t*t
chi=a.tanh()
r=(-4*a).exp()
den=det(rows(a,1,0,0))
z=zeta(a+t)
need(abs(den)>B('.01'), den)
need(B('.01')<z[1]<100, z[1])
need(0<r<B('.03') and 4*a>B('3.8'))
need(B('.7')<chi<B('.8') and abs(chi-2*a)<2)
need(abs(2*a)>1)
print('PASS pencil and choice of parameter, abs(det C) > .01, .01 < zeta prime < 100')
z[0]=0
# Here h = -t^2 exactly. The cycle width has positive linear coefficient.
ah=a+z.reversion()(u.exp()-1)
d=S([chi])
f=cycle(ah,t,d)
g=cycle(ah,t,d+u)
k=cycle(ah,2*t,d)
p,q=(k[2]-f[2])/3,g[2]-f[2]
b,c=(k[3]/2-f[3])/3,g[3]-f[3]
L=p*c-b*q
v=(q*(f[3]-b)-c*(f[2]-p))/L
D=(b*(f[2]-p)-p*(f[3]-b))/L
need(abs(L)>B('.0001') and max(map(abs,(p,q,b,c)))<100, L)
need(1<v<16,v)
ell=v.sqrt()*chi
need(1<ell<2,ell)
need(B('.1')<1/(2*ell*ell)<1)
print('PASS cycle determinant > 1e-4 in modulus, 1 < W < 16, 1 < ell < 2')
w=t*v.sqrt()
d=d+D*u
f=cycle(ah,w,d)
even,odd=f[4],f[5]/w[1]
w[3]=(q*odd-c*even)/(2*w[1]*L)
d[4]=(b*even-p*odd)/L
M=multiplier(ah,w,d)
a2=M[2]
a4=M[4]-a2*a2/2
need(a2.contains(-2))
# log M = 2 h - 2 sigma(0) h^2 + ...
sigma=-a4/2
need(B('1.8')<sigma<B('1.95'),sigma)
print('PASS multiplier, 1.8 < sigma(0) < 1.95')
for i in range(2,66):
    x=(-u/2).exp()**i*(-1)**i
    plus=a+z.reversion()((-u).exp()-1)
    deti=det(rows(plus,1,0,x))
    if i%2:
        need(deti[0].contains(0))
        need(abs(deti[2])>B('.005'))
        need((deti[2]-den*(i-1)*(1-r)/2).contains(0))
    else:
        need(abs(deti[0])>B('.005'))
print('PASS all 64 even and regularized odd coefficient denominators through degree 65')
need(2**1024>10**300)
need(10+14*10**6<10**8)
print('PASS depth inequality for the analytic size budget')
