"""Arithmetic margins of Chart102 and Inversion102. Requires python-flint."""
from flint import arb as B, ctx
ctx.prec=220
def need(ok):
    if not ok: raise ArithmeticError('failed margin')
h=B("1e-20")
need(B("4.7")/B("4.75")*B("1.001")<1 and 4*(B("1.2")-10**6*h)>B("4.75"))
rad=(B(".25")**2+B(".0005"))*B("1.3")
lg=-(1-rad).log()
D=(1+2*lg)/B(".999")
need(lg<B(".086") and (D*B(".0005")).exp()*D<B("1.18"))
need((D*B(".0005")).exp()*2*rad/B("1.3")/((1-rad)*B(".999"))<B(".14"))
need(B(".25")/(1-rad).sqrt()<B(".27"))
need(B(".6")+B(".0005")*B("1.08")**60<B(".66"))
pi=B.pi()
need(B(".8")*(1-(-pi).exp())+1-(pi/10).exp()>B(".12")*pi)
need((pi/10).exp()<B("1.37") and 1/((1-B(".09"))*25)<B(".045"))
need(2*B("1e9")*36*B("1e-17")<1)
need(10**18*h<B(".02"))
cost=3*B("6.3e-6")*B("52.5")*(B("52.5")/36)**18
need(cost*(1+1000*h)**17<B(".89"))
need(cost*B("1.37")**17*(B(25)/700)**11<B(".01"))
print('PASS chart, angle, rate, weak direction and defect. Ratio at unit damping',cost.str(8))
# Compact residual derivative at fixed inputs and exact preconditioner cost
dr=22*B("4.72")
need(dr*(1+B("2.63"))+22+B(".023")*(dr*(1+B("4.36"))+22)+B(".092")*22*B("5.36")<1000)
need(2*h*1000*2*34/B(".009")<B("1e-12"))
need(h*(10+750*B(40).sqrt())+B("6.01e-17")<B("1.1e-16"))
need(B(200)*(h*(10+750*B(61).sqrt())+B("6.01e-17"))+10**4*h<B("5e-14"))
need(200*(10+750*B("1.2").sqrt())+10**4<2*10**5)
need(B(".8")*(B(".92")-B(".001")/2)-B(".08")*B("1.001")>B(".64"))
L=B(10)**17
E=3*B("1e-14")*(B(36)/58)**18
v=2*10**5*h*B(60).sqrt()+E
need(v<B("1.56e-14"))
def tail(s):
    return 2*v*(1/s+1/(B("4.8")*s**2))+4/(B(".08")*s)**2*(4*10**5*h/B(60).sqrt()+E/60+10**4*2/(3*L*L.sqrt()))
def val(s,q):
    return tail(s)+2*(26*q+34*B("5e-14"))
need(tail(B(".001"))<B("3.4e-7") and val(B(".001"),B("3e-9"))<B("6e-7"))
need(val(B(3),B("2.1e-8"))<B("2e-6"))
print('PASS vertical comparison, errors below',val(B(".001"),B("3e-9")).str(8),val(B(3),B("2.1e-8")).str(8))
need((-2/B(1).exp()).exp()>B(".45"))
for b,a,d in [(B("1.5"),B(".45"),24),(B("2.5"),B("1.5")**B("2.3"),720),(B(3),B("2.5")**B("4.2"),5040)]:
    need(B(".014")*2*pi*(-2*b).exp()*a/d>B("2e-6"))
for a,b,d in [(".375",".278",".009"),("1.617",".569",".10")]:
    need((B(a)-B(b))/9>B(d))
print('PASS bridge and slit margins')
