'''Additional small-rate certificate. Standard Python, run with low88.py.'''
from low88 import *

def certify(par):
    l,r,s,a,b,E,P,Q,q=par
    A=(1-a)**2/P+(1-b)**2/Q
    C=r*(a*a/P+b*b/Q)
    D=s*(a*(1-a)/P+b*(1-b)/Q)
    k=D/(A+C)
    xi=2*k/(1+(1-4*k*k).sqrt())
    mu=xi/s
    inside(mu,R(32,100),R(47,100))
    for up,coefs in [(True,[920,1170,1045,1055,1030,1020]),
                     (False,[600,970,930,980,970,980])]:
        F=[R(u,1000) for u in coefs]
        ratio=[mu*z for z in F]
        d=q
        prod=q
        for j in range(1,6):
            d=d*ratio[j-1]
            prod=prod*F[j-1]
            lt(d,R(5,100))
            face(par,d,(-1)**(j+1),1/ratio[j-1],ratio[j],up)
        d=d*ratio[-1]
        lt(d,R(5,100))
        for sig in [1,-1]:
            for i in range(4):
                face(par,span(i*d/4,(i+1)*d/4),sig,1/ratio[-1],ratio[-1],up)
        inside(prod*F[-1]**15,R(31,1000),R(17,100))
        lt(d*ratio[-1]**14,R(1,10000000))
def cover(i,j):
    try:
        certify(params(I(i,j)))
        return 1
    except ArithmeticError:
        if j-i<T//100000:raise
        m=(i+j)//2
        return cover(i,m)+cover(m,j)
if __name__=='__main__':
    print('PASS two-sided amplitude strips on',sum(cover(i*T//100,(i+1)*T//100) for i in range(70)),'subintervals')
