'''Out-of-window checks against the original switch equations.
The ratios below test the center only. They do not prove a convergence rate.'''
from pathlib import Path
import profiles99 as p
from flint import arb as B, ctx
src=Path('jets96.py').read_text().split('if __name__')[0]
assert src.count('return True')==1
exec(src.replace('return True','return z,U,V'))
ns={}
exec(Path('drift99.py').read_text().split("print('PASS critical")[0],ns)
b=ns['gamma0']-ns['gamma']/2
W=ns['W']
def ref(n,s):
    y=B(0)
    for j in range(210-n%2,0,-2):
        d=B(j)/2
        y=d*p.t[j]+s*y/(d+1+p.rho*s)
    q=1-B(n%2)/2
    return y*s**(q-1+p.rho*s)/(q+1+p.rho*s).gamma()
for L,N in [('3.66',110),('3.75',240),('3.79',486)]:
    ctx.prec=9*N+450
    z,U,V=jets(L,N)
    eps=1-z*z
    T=-2*(U[1]+V[1])
    need(T>0 and eps*N<4)
    tilt=(eps/(2*W)).sqrt()*(-(p.rho*(1/eps).log()+b)*eps/2).exp()/T
    need(all(U[j]+V[j]<0 for j in range(1,N+1)))
    ctx.prec=225
    ratios=[]
    for i in [N//8,N//4,N//2]:
        for j in [2*i-1,2*i]:
            s=eps*j/2
            t=-2*(U[j]+V[j])*tilt**j/eps
            v=t/ref(j,s)
            need(v>0 and v.rad()<B('1e-15'))
            ratios.append(round(float(v),6))
    print('PASS',L,N,'center signs and grid / profile ratios',ratios)