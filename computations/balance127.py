"""Sharp secant price conditional on the entire actual collar. Unknown modes unused."""
import io,contextlib
from math import perm
with contextlib.redirect_stdout(io.StringIO()):
    from adverse126 import co,geo,B,C,K,b,ctx
if not __debug__:raise RuntimeError
ctx.prec=1300
s=B(2)**-236
A,D=co[0][1],co[1][1]
assert 577<A<578 and 206000<D<206100
k0=(2*A/s).sqrt()
assert B('1.12e37')<k0<B('1.14e37')
shift=D/A-2*A/3
assert B('-28.13')<shift<B('-28.11')
assert B('1.02261e-34')<(2*A*s).sqrt()<B('1.02263e-34')
print('balanced index, shift',k0.str(9),shift.str(9))
assert min(C(m) for m in range(249,800))>2
assert geo(800)*800<B('1e-380') and 2*K/b>B('1.01e-7')
# Compare 577/k + ks/2 at both ends, with monotone derivative away from the band.
assert B(577)/(k0/2)+k0*s/4>B('1.15e-34')
assert B(577)/(2*k0)+k0*s>B('1.15e-34')
assert 2*k0*s<B('3e-34')
def cap(k):return (k*s).exp()*B('6.327e28')*(2*s)**12/(132*b*s)
assert cap(2*k0+2)<B('1e-740')
k=34*2**118
def upper(k):return (1+sum(v[1]/perm(k-1,j) for j,v in enumerate(co,1)))*(s*k).expm1()/(s*k)+cap(k)
assert upper(k)<1+B('1.02263e-34')
assert (2*(A-B('1e-380'))*s).sqrt()>B('1.02261e-34')
print('PASS bracket at trial integer',k,'excess upper', (upper(k)-1).upper().str(11))
# Difference on the analytic disk of the auxiliary reciprocal-degree parameter.
r=B('1e-4')
charge=(5000*r*(1+2*r)).exp()*(1+sum(t[1]*(r/(1-10*r))**i for i,t in enumerate(co,1)))
assert charge<3
assert 6/r**4/(1-2/k0/r)<10**17
assert 8*2*B(578)/3+B(2)*358<4000 and 8*578+4*358<7000
assert B(10)**18/(k0/2)**2/(2*s*k0)<B('1e-20')
assert (10**8/2+7000*10**4)/k0+B('1e-20')<B('1e-18')
print('PASS Cauchy price and neighboring-index uncertainty below 1e-18')
