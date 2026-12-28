"""Adversarial numerical checks for the signed finite inverse with nonzero sigma.
No proof uses these diagnostics. Inputs include both signs, a primitive,
translated paths, mixed children, a real point near a cycle, and a complex mesh.
"""
from mpmath import mp as m
m.dps=48
I=m.j
pi=m.pi
sigma=m.mpf("1.8809412699961461")
xs,ws=m.gauss_quadrature(68,"legendre")
nodes=[((x+1)/2,w/2) for x,w in zip(xs,ws)]
def quad(f,u,v):
    return (v-u)*sum(w*f(u+(v-u)*x) for x,w in nodes)
def trial(h,s,T,theta):
    def V(x):return -x*(h+x*x)/(2*(1-sigma*x*x))
    def flow(x,t):
        # ratio r = u(t)/u(0) near 1. Implicit time law.
        r=1
        for _ in range(5):
            z=(t+sigma*m.log(r))/(1+h*sigma)
            e=m.expm1(h*z)/h if h else z
            r-= (r-1-(h+x*x)*e)/(1-(h+x*x)*(1+h*e)*sigma/((1+h*sigma)*r))
        z=(t+sigma*m.log(r))/(1+h*sigma)
        assert abs(r-1-(h+x*x)*(m.expm1(h*z)/h if h else z))<m.mpf("1e-43")
        return x/m.sqrt(r)
    def X(x):return -flow(x,1)
    def source(x):
        d=X(x)
        b=X(d)
        return (1+d)*(2+b)**2/(1-d*b)
    def g(x):return V(x)*source(x)
    def primitive(x):
        return quad(lambda v:(source(v)-source(-v))/2,flow(x,m.mpf(".5")),0)
    def full(x,cap):
        a=m.mpf(".5")
        def f(w,side):
            v=flow(x,w)
            p,q=g(v),g(-v)
            return ((m.cot(pi*w)+side*I)*(p+q)+m.csc(pi*w)*(p-q))/(4*I)
        result=0
        for side in [1,-1]:
            b=a+T*m.exp(side*I*theta)
            result-=side*(quad(lambda w:f(w,side),b,b+1) if cap
                           else quad(lambda w:f(w,side),a,b))
        return result
    caps=full(s,True)
    prim=primitive(s)-primitive(X(s))
    drift=g(s)-g(X(s))+prim+full(s,False)-full(X(s),False)-g(s)
    assert abs(drift+caps)<m.mpf('1e-24')
    for wrong in (drift-caps,drift+caps-prim,drift+caps+g(X(s))-g(-X(s))):
        assert abs(wrong)>m.mpf('1e-14')
for h,s,t in [('0','.117','1.17'),('-.014','-.12','1.24'),
              (m.mpc('.007','.011'),m.mpc('.117','-.014'),'1.48')]:
    trial(m.mpc(h),m.mpc(s),m.mpf(t),m.mpf('1.315'))
print('PASS three nonlinear contour trials at residual <1e-24, sigma nonzero')
print('PASS all nine mutations rejected, each discrepancy >1e-14')
