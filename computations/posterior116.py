"""Theorem 153 for full energy. Sample balls, independent derivative bound.
Returned intervals enclose all compatible values, with outward rounding.
Incompatibility is an error, never a certificate. Run with assertions enabled.
"""
from oracle116 import B,Z,ctx,inputs,margins,N,D
class Inconsistent(ValueError):pass
def posterior(samples,radius,derivative,terms=24):
    s,r,b=inputs(samples,radius,derivative)
    if not isinstance(terms,int) or terms<1:raise ValueError("positive term count required")
    n=len(s)
    obs=Z.dft(s)
    if any(not z.is_finite() or not z.imag.contains(0) for z in obs):
        raise Inconsistent("need real Fourier data")
    q=r**n
    if not q<1:raise ArithmeticError('increase precision')
    rows={}
    loss=B(0)
    for j in range(225,n):
        y=j*obs[j].real/(n*r**j)
        e2=sum((j*q**l/(j+n*l))**2 for l in range(1,terms+1))
        rem=(j*q**(terms+1)/(j+n*(terms+1)))**2/(1-q*q)
        L=1+e2+B(0,rem.upper())
        if not L>0:raise ArithmeticError('increase precision')
        rows[j]=(y,L)
        loss+=y*y/L
    if not loss.is_finite():raise ArithmeticError('increase precision')
    if loss>b*b:raise Inconsistent("minimum cost exceeds budget")
    R2=(b*b-loss.lower().max(0)).upper()
    def interval(a):
        if type(a)!=int or a<225:raise ValueError('degree must be at least 225')
        l,j=divmod(a,n)
        if j<225:return B(0,R2.sqrt().upper())
        y,L=rows[j]
        k=j*q**l/a
        err=(R2*(1-k*k/L).upper().max(0)).upper().sqrt()
        out=k*y/L+B(0,err.upper())
        if not out.is_finite():raise ArithmeticError('increase precision')
        return out
    return loss,interval

def forced(samples,radius,derivative):
    # Stop only when the full remaining tail has a valid cubic comparison.
    b=B(derivative).upper()
    _,I=posterior(samples,radius,b)
    for a,v,m,_ in margins():
        if a>=226 and a**3>=D*b:return True
        if not (-I(a)>a*m*v if a==225 else I(a)>-a*m*v):return False
    return 2301**3>=D*b

def test():
    ctx.prec=384
    n=256
    r=(B(1)/2).root(n)
    def data(c):return [len(c)*v for v in Z.dft(c,inverse=True)]
    c=[B(0)]*n
    c[225]=3*r**225-2*r**481
    c[226]=r**226
    c[0]=10**45+5*r**256
    s=data(c)
    E=(B(675)**2+962**2+226**2+1280**2).sqrt()
    p,I=posterior(s,r,E)
    assert p>0 and p<E**2
    for a,t in [(225,675),(481,-962),(226,226),(256,1280),(300,0)]:
        assert I(a).contains(t)
    try:posterior(s,r,100)
    except Inconsistent:pass
    else:raise AssertionError('incompatible energy accepted')
    print('PASS known multibin solution, hidden coefficient, alias, incompatible budget')
    s=[Z(0)]*n
    p,I=posterior(s,r,3000)
    assert p==0 and not I(225).contains(1000) and I(256).contains(3000)
    assert forced(s,r,3000)
    print('PASS zero data at 256 and B=3000 beyond derivative-only budget')
    s=[Z(0)]*N
    r=(B(41)/1000).root(N)
    assert forced(s,r,224381) and not forced(s,r,224382)
    print('PASS zero data, sharp hidden-mode obstruction at 2048')
    c=[B(0)]*N
    c[225]=10*r**225
    c[226]=170000*r**226/226
    s=data(c)
    obs=Z.dft(s)
    assert (obs[225].real/(N*r**225)).contains(10) and (226*obs[226].real/(N*r**226)).contains(170000)
    assert not forced(s,r,224381)
    assert forced(s,r,170015)
    print('PASS all-row energy changes the decision for identical data')
    print('Synthetic real data only. Full derivative norm required.')
if __name__=='__main__':test()
