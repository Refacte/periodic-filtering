"""Propagate the independently certified intervals through both log constants.
The continuous passage and slit arguments are separate from this finite computation.
"""
import fresh110 as cert
from flint import arb as R, acb as Z, ctx

ctx.prec=350
p=R.pi()
A=2*p*p
u,v=cert.c1.real,cert.c1.imag
b=p*cert.omega
# Recompute in real arithmetic, including the contribution of the opposite pair.
phase=u*b.sin()-v*b.cos()
mixed=p*(u*u+v*v)
K= -phase*(A/2).exp()/(2*p)
L= -(phase+mixed)*(A*(cert.rho-R('.5'))).exp()/(2*p)
cert.check((K-cert.K).contains(0))
cert.check(R('-.07856')<phase<R('-.07855') and R('.03750')<mixed<R('.03751'))
cert.check(abs(L-R('4503064022.21386'))<R('.00001'))
cert.check(L>K>0)
cert.check(abs(L-R('4503064022.2138559861'))<R('1e-10'))
print("PASS physical log constants K, L",K.str(23),L.str(22))
print("phase imaginary part, opposite mode correction",phase.str(22),mixed.str(22))
print("even and odd k normalized limits",(K-L).str(22),(K+L).str(22))
# Four alternative formulae with wrong parity, mean, radial orientation or period.
fac=(A*(cert.rho-R('.5'))).exp()/(2*p)
for test in [-fac*(-phase+mixed), -fac*phase, -L, L*(-A*cert.rho).exp()]:
    cert.check(abs(test-L)>R('1e9'))
print("PASS large separation from all four incorrect conventions")

