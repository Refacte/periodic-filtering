"""Validated first and second logarithmic scale derivatives (Cutoff-review103.md).
Run from this package root with Python 3.12 and python-flint 0.9.0.
Import exports p1, p2, rho, rhop, k0, sigma2, c3 as Arb balls. No h sample is evaluated.
"""
from pathlib import Path
from flint import arb as B, arb_series as P, ctx


def need(ok):
    if not ok:
        raise ArithmeticError('scale derivative certificate failed')


def original():
    # Use the algorithm of singlelog102, recalculating the scalar inputs
    # with a finer real root enclosure and greater working precision.
    code = Path('singlelog102.py').read_text(encoding='utf8')
    enter = """exec(Path('drift99.py').read_text().split("print('PASS critical")[0], drift)"""
    src = Path('drift99.py').read_text(encoding='utf8').split("print('PASS critical")[0]
    need(code.count(enter)==1 and src.count('prec=290')==src.count('range(110)')==1)
    src = src.replace('prec=290','prec=1024').replace('range(110)','range(820)')
    # One higher h order through the seventh physical center coefficient.
    for old,new in [('ctx.cap = 4','ctx.cap = 5'),('range(1,4):','range(1,5):'),
                    ('range(4)))','range(5)))'),('p.prec>=4','p.prec>=5'),
                    ('p[3]], prec=3','p[3],p[4]], prec=4'),('range(6)]','range(8)]'),
                    ('range(1,6):','range(1,8):'),('range(2,6):','range(2,8):')]:
        need(code.count(old)==1)
        code = code.replace(old,new)
    ns = {'print': lambda *args, **kwargs: None, 'source': src}
    exec(code.replace(enter, 'exec(source, drift)'),ns)
    need(ctx.cap==5 and ctx.prec==1024)
    ctx.cap=4
    return ns


def raw_cubic(critical):
    """Check the cubic by uneliminated current and delayed residuals."""
    x = P([0,1])
    zero, one = P([]), P([1])
    z = -(-x/2).exp()

    def residual(alpha, z, a, t):
        n = len(a)-1
        r = (-4*alpha).exp()
        chi = (alpha.exp()-(-alpha).exp())/(alpha.exp()+(-alpha).exp())
        def expseries(sign):
            # k e_k = sum_{i=1}^k i alpha (t_i +/- a_i) e_{k-i}
            e = [(sign*alpha).exp()]
            for k in range(1,n+1):
                e.append(sum(i*alpha*(t[i]+sign*a[i])*e[k-i] for i in range(1,k+1))/k)
            return e
        plus, minus = expseries(1), expseries(-1)
        b = []
        for k in range(n+1):
            b.append((plus[k]-minus[k])/2-sum(a[i]*b[k-i] for i in range(1,k+1)))
        U = (plus[n]+minus[n])/2+(2+chi)*b[n]-sum(t[i]*b[n-i] for i in range(1,n+1))
        V = 4*b[n]
        X = z**n
        return ((2+chi+(2-chi)*X)*a[n]+(X-1)*(t[n]+sum(a[i]*t[n-i] for i in range(1,n))),
                ((1-r*X)*U-V)/alpha**2)

    def rows(alpha,z,a,t):
        f,g = residual(alpha,z,a+[zero],t+[zero])
        u,v = residual(alpha,z,a+[one],t+[zero])
        w,r = residual(alpha,z,a+[zero],t+[one])
        u,v,w,r = u-f,v-g,w-f,r-g
        return u,w,v,r,f,g,u*r-v*w

    def det(alpha,z):
        return rows(alpha,z,[zero],[zero])[-1]

    # Use the determinant itself for the physical branch instead of G.
    alpha = P([critical])
    d = det(alpha+x,P([-1]))[1]
    need(not d.contains(0))
    for i in range(1,4):
        e = det(alpha,z)
        need(e.prec>=4)
        alpha -= x**i*(e[i]/d)
    need(all(det(alpha,z)[i].contains(0) for i in range(4)))
    u,w,_,_,_,_,_ = rows(alpha,z,[zero],[zero])
    a,t = [zero,-w/u],[zero,one]
    u,w,v,r,f,g,D = rows(alpha,z,a,t)
    need(not D[0].contains(0))
    a.append((w*g-r*f)/D)
    t.append((v*f-u*g)/D)
    u,w,v,r,f,g,D = rows(alpha,z,a,t)
    # At order three det M((-mu)^3) has exact zero constant
    # and nonzero h coefficient. Strip its sole factor h.
    need(D.prec>=4 and D[0].contains(0) and not D[1].contains(0))
    cubic = (v*f-u*g)/P([D[1],D[2],D[3]],prec=3)
    need(cubic.prec>=3)
    return alpha,cubic


def compute():
    ns = original()
    t = ns['T'][3]                       # h [w^3] t(w)
    need(t.prec>=3 and t[0]>0)
    alpha, check = raw_cubic(ns['drift']['a'])
    need(all(alpha[i].overlaps(ns['alpha'][i]) for i in range(4)))
    need(all(t[i].overlaps(check[i]) for i in range(3)))
    need(t[0].overlaps(ns['drift']['W']))
    rho,rhop = ns['rho'],ns['second']  # quintic coefficient
    # p = (log(1+h rho_h) - log(t/t[0]))/2
    v = t[1]/t[0]
    p1 = (rho-v)/2
    p2 = rhop-rho**2/2-t[2]/t[0]+v**2/2
    checkp = (P([1,rho,ns['rhop']]).log()-(check/check[0]).log())/2
    need(checkp.prec>=3 and checkp[1].overlaps(p1) and (2*checkp[2]).overlaps(p2))
    need(p1.overlaps(ns['first']))
    k0 = (p1+p2)/2+B(5)/48+rho/4
    need(B('-.101407')<p1<B('-.101406') and B('.190027')<p2<B('.190028'))
    need(B('.618712')<k0<B('.618713'))
    need(all(a.rad()<B('1e-170') for a in (p1,p2,rho,rhop,k0)))
    # Coefficient of h^2 in rho_h from fifth and seventh center ratios.
    # The latter combination cancels the varying fifth polynomial term.
    jet = ns['jet']
    q5 = ns['ratio']
    q7 = ns['T'][7]/t**3
    need(min(t.prec,q5.prec,q7.prec)>=4)
    ell = jet['t'][1]
    beta = jet['t'][5]/ell
    beta1 = ns['physical'](jet['cols'].index((1,5)))*4**5/ell-beta*p1
    s5 = q5[3]+2*rho*rhop-rho**3-4*beta1+8*rho*beta
    q = q7-5*q5
    need(q.prec>=4 and (q[0]+5).contains(0) and (q[1]+2*rho/3).contains(0))
    need((q[2]+2*rhop/3-2*rho**2).contains(0))
    sigma2 = -3*q[3]/2+6*rho*rhop-5*rho**3+12*jet['t'][7]/ell
    need(s5.overlaps(sigma2) and s5.rad()<B('1e-55'))
    c3 = -(rho/3+rhop+sigma2)/2
    need(sigma2.rad()<B('1e-170') and c3.rad()<B('1e-170'))
    need(abs(sigma2-B('5.8055718683271917200'))<B('1e-19'))
    need(abs(c3+B('2.50167242621287056263043'))<B('1e-23'))
    return p1,p2,rho,rhop,k0,sigma2,c3


_prec,_cap = ctx.prec,ctx.cap
try:
    p1,p2,rho,rhop,k0,sigma2,c3 = compute()
    if __name__=='__main__':
        print('PASS agreement on the rate through h^3 and scaled cubic through h^2')
        print('PASS p prime',p1.str(44))
        print('PASS p double prime',p2.str(44))
        print('PASS K + omega/4 + fold derivative/2',k0.str(44))
        print('PASS rho_h quadratic coefficient, fifth/seventh agreement',sigma2.str(44))
        print('PASS cubic single log in log radius',c3.str(44))
finally:
    ctx.prec,ctx.cap = _prec,_cap
