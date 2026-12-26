'''Finite high precision tests of Sections 333-336.
Reference geometric masses and a signed two-geometric mixture.'''
from mpmath import mp
from math import isqrt
mp.dps=540
def need(test):
    if not test:raise ArithmeticError
def evaluate(y,d):
    M=mp.matrix([[y[i+j] for i in range(d)] for j in range(d)])
    p=list(mp.lu_solve(M,mp.matrix([-y[i+d] for i in range(d)])))+[mp.mpf(1)]
    # Test the implementation which bypasses a degree d+1 solve.
    def cost(r):
        return mp.fsum(p[i]*p[j]*y[i+j+r] for i in range(d+1) for j in range(d+1))
    h=cost(0)
    return h,cost(1)/h,mp.fdot(p,p)
def trial(z,q,d,w):
    z=mp.mpf(z);mu=abs(z);q=mp.mpf(q)
    y=[1/(1-q*z**j)-w/(1+q*z**j/2) for j in range(2*d+2)]
    h,a,n=evaluate(y,d)
    def fit(k,err):
        m=d+k
        b=[v+err*abs(h)*(-1)**(i//2) for i,v in enumerate(y[:m])]
        P=[mp.mpf(1)]
        for j in range(m):
            P=[x-z**j*r for x,r in zip(P+[0],[0]+P)]
        for _ in range(m,2*d+2):
            b.append(-mp.fdot(P[1:],b[::-1][:m]))
        H,A,N=evaluate(b,d)
        return abs(H/h-1),abs(A-a),abs(N/n-1)
    k=1+isqrt(2*d-1)
    ideal=fit(k,0)
    need(max(ideal)<200*mu**(2*d))
    need(ideal[0]<200*abs(q)**k*mu**(k*k))
    noisy=fit(k,mu**(2*d))
    need(max(noisy)<2000*mu**(2*d))
    return fit(1,0)[0]>100*mu**(2*d)
count=0
for d in (8,13,19,24):
    for z,q,w in [('-0.48','.84',0),('-.6','-.87',0),('-.56','-.8',mp.mpf('.7'))]:
        count+=int(trial(z,q,d,w))
need(count>=10)
print('PASS 12 exact input models, 12 input perturbations and',count,'failures of a one-extra-moment control')
