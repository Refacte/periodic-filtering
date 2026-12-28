"""Numerical falsification tests of the finite signed contour, not an enclosure.
Use mpmath. The affine u model has sigma=0. It retains the cycle and parity.
The source is V exp(s) so g_+/V = sinh(s) exactly.
"""
from mpmath import mp as m
m.dps=53
i=m.j
pi=m.pi
a=m.mpf('0.5')
def check(p):
    if not p: raise ArithmeticError
def trial(h,s,theta,T):
    def V(s):return -s*(h+s*s)/2
    def g(s):return V(s)*m.exp(s)
    def S(w):
        # phi_w(s) for sigma=0, factored to select its sign at w=0
        return s/m.sqrt(m.exp(h*w)+s*s*(m.expm1(h*w)/h if h else w))
    def kernel(par,sign,w):
        return pi*((m.cot(pi*w)+sign*i) if par==1 else m.csc(pi*w))
    def f(w,par):
        v=S(w)
        return (g(v)+par*g(-v))/2
    def integral(par,shift):
        val=0
        for sign in (1,-1):
            d=m.exp(i*sign*theta)
            val-=sign*d*m.quad(lambda t:kernel(par,sign,a+t*d)*
                     f(a+t*d+shift,par),[0,T])
        return val*par**shift/(2*pi*i)
    def cap(par):
        val=0
        for sign in (1,-1):
            t=a+T*m.exp(i*sign*theta)
            val-=sign*m.quad(lambda x:kernel(par,sign,t+x)*f(t+x,par),[0,1])
        return val/(2*pi*i)
    def total(j):
        return g((-1)**j*S(j))+1-m.cosh(S(a+j))+sum(integral(par,j) for par in (1,-1))
    caps=cap(1)+cap(-1)
    discrepancy=total(0)-total(1)-g(s)
    check(abs(discrepancy+caps)<m.mpf('1e-42'))
    check(abs(discrepancy-caps)>m.mpf('1e-18'))
    check(abs(m.cosh(S(a+1))-m.cosh(S(a)))>m.mpf('1e-8'))
    check(abs(g(S(1))-g(-S(1)))>m.mpf('1e-6'))
for h,s,theta,T in [(0,'.086','1.28','1.13'),('.007','-.14','1.38','1.9'),
       (m.mpc('-.004','.005'),m.mpc('.11','.01'),'1.34','2.12'),
       (m.mpc('-.021','.008'),m.mpc('-.135','.007'),'1.27','1.2')]:
    trial(m.mpc(h),m.mpc(s),m.mpf(theta),m.mpf(T))
print('PASS four finite signed contour examples, numerical residuals below 1e-42')
print('PASS all four reject reversed caps, missing primitive and missing character flip')
