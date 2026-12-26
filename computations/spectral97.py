'''Diagnostic on signed and unsigned geometric masses, using mpmath.
The finite row truncation checks the algebra of the normalization.
A numerical check does not certify the limiting price.'''
from mpmath import mp
mp.dps=390
def need(g):
    if not g:raise ArithmeticError
def case(t,z,s,d):
    y=[1/(1-t*z**j) for j in range(7*d+4)]
    S=mp.matrix([[s**j*y[j+k] for k in range(d+1)] for j in range(6*d)])
    delta2=mp.eigsy(S.T*S,eigvals_only=True)[0]
    def solve(n):
        H=mp.matrix([[y[i+j] for j in range(n)] for i in range(n)])
        return list(mp.lu_solve(H,mp.matrix([-y[i+n] for i in range(n)])))+[mp.mpf(1)]
    p=solve(d);q=solve(d+1)
    h=mp.fdot(p,y[d:2*d+1]);alpha=p[-2]-q[-2]
    need(alpha!=0 and delta2>0)
    f=lambda i: s**i*sum(p[j]*p[k]*y[i+j+k] for j in range(d+1) for k in range(d+1))/h
    need(abs(f(0)-1)<mp.mpf('1e-120') and abs(f(1)-s*alpha)<mp.mpf('1e-120'))
    scale=delta2*mp.fdot(p,p)/(s**(2*d)*h**2)
    first=2*s**2*alpha/(1-z)
    return scale,abs(scale-1-first)/z**(2*d)
for t,z,s in [('0.81','-0.65','0.31'),('-0.89','-0.72','0.57'),('.41','-.47','.8')]:
 for d in (4,8,12,16):
    a,b=case(mp.mpf(t),mp.mpf(z),mp.mpf(s),d)
    need(b<40)
    print('PASS',t,z,s,d,mp.nstr(mp.sqrt(a),11),mp.nstr(b,6))
