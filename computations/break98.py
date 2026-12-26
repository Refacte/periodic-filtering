'''Adversarial finite checks and a counterexample to a stronger sign rule.
python-flint 0.9.0. Uses the unscaled recurrence of jets96 verbatim, only
returning its arrays to test more quantities.'''
from flint import arb as D, arb_series as P, ctx
from pathlib import Path
ctx.prec=2600
N=257
ctx.cap=N+1
exec(Path("jets96.py").read_text().split("if __name__")[0].replace("return True","return z,X,U,V"))
def calc(L):
    z,X,U,V=jets(L,N)
    g=D(L)/4
    a=(P(V)-P(U))*2-1;t=2+g.tanh()-2*(P(V)+P(U))
    a=P([0]+a.coeffs()[1:]); t=P([0]+t.coeffs()[1:])
    b=g*(1+a); w=g.tanh()-t
    c=(b.exp()+(-b).exp())/2
    s=(b.exp()-(-b).exp())/(2*b)
    J=((1+a)**2+w**2-4)*s+2*w*(c-s)/g
    return z,a,t,J

rates=['.00025','.1','.249999','.25','.30001','.45','.75','1','1.1475','1.4',
       '2','2.5','2.8','3.2','3.45','3.64','3.75','3.815','3.829','3.83','3.830016']
for rate in rates:
    z,a,t,J=calc(rate)
    need(all(a[i]>0 and t[i]>0 and J[i]>0 for i in range(1,N+1)))
    if rate in ['.25','2','3.83']:
        need((-J*t.derivative())[1]<0)
    if rate=='2':need((-J*a.derivative())[1]<0)
    if rate in ['3.83','3.830016']:
        eps=1-z*z
        need(eps*(N//2)<D('.001'))
        p=P([t[i] if i%2 else 0 for i in range(N+1)])
        sq=p*p; cube=sq*p
        for i in range(1,N+1):
            if i%2:
                need(D('1.34')*t[i]<a[i] and a[i]<D('1.35')*t[i])
                if i>=3:
                    g=eps*(i//2)*t[i]/cube[i]
                    need(g>D('.18') and g<D('.23'))
            else:
                need(t[i]>D('.06')*sq[i] and t[i]<D('.12')*sq[i])
                need(a[i]<D('.0006')*sq[i])
print('PASS',N*len(rates),'orders with strict signs for center, width, height and nonconstant Jacobian terms')
print('PASS all parity inequalities to 257 at both near-critical rates by direct unscaled recurrence')
print('PASS negative linear term of -J times center derivative at .25, 2, 3.83 and width derivative at 2')
