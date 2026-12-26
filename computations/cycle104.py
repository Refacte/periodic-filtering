"""Two-cycle computation of the analytic log coefficient germ.
Run with Python 3.12 and python-flint 0.9.0. See Cycle104.md.
All public arrays have coefficients in u, not in the auxiliary s.
"""
from pathlib import Path
from flint import arb as B, arb_series as S, ctx
from math import comb


def need(p, *info):
    if not p:
        raise ArithmeticError(info)


def vanishes(f, length):
    need(f.prec >= length)
    for k in range(length):
        need(f[k].contains(0), k, f[k].str(10))


def rows(a, p, t, x):
    # First and second rows of C' + x B'. The second row includes factor a^2.
    r = (-4*a).exp()
    c = 1 - 2/(1 + (2*a).exp())
    e = (a*p).exp()
    g, b = (e + 1/e)/2, (e - 1/e)/(2*p)
    j, y = (a*g-b)/p, (a*t).exp()
    return [2*(1+x)+(1-x)*(c-t), p*(x-1),
            y*((1-r*x)*(a*b*p+(2+c-t)*j)-4*j),
            y*((1-r*x)*(a*g+(2+c-t)*a*b-b)-4*a*b)]


def det(q):
    return q[0]*q[3] - q[1]*q[2]


def zeta(a):
    # mu^2 - 1 on the smaller positive root branch.
    r = (-4*a).exp()
    base = det(rows(a, 1, 0, 0))
    q = 1+r-det(rows(a, 1, 0, -1))/base
    return 4/(q+(q*q-4*r).sqrt())**2 - 1


def bracket(seed, fun, tol):
    # The Newton steps propose a center. Only the final interval test matters.
    y = B(seed)
    for _ in range(16):
        f, df = fun(y)
        y = (y-f/df).mid()
    l, r = y-tol, y+tol
    box = l.union(r)
    need(fun(l)[0]>0 and fun(r)[0]<0 and fun(box)[1]<0)
    return box


def roots(dps):
    ctx.dps = dps
    ctx.cap = 3
    tol = B('1e-'+str(dps-40))
    def onset(x):
        a = (2*x).tanh()
        return a-x, 1-2*a*a
    def extrema(x):
        f = zeta(S([x, 1]))
        need(f.prec>=3)
        return f[1], 2*f[2]
    A = bracket('.95750402407726874', onset, tol)
    C = bracket('1.524478275954649', extrema, tol)
    R = zeta(C)
    need(B('.95750')<A<B('.95751') and B('1.52447')<C<B('1.52449'))
    need(B('.20289')<R<B('.20290') and zeta(A).contains(0))
    return A, C, R


def op(f):
    return S([(-1)**i*c for i, c in enumerate(f.coeffs())], prec=f.prec)


def cycle(a, w, d):
    # Second row for p=1+w, t=tanh(a)-d/p with common exponential removed.
    p = 1+w
    e = (a*p).exp()
    g, b = (e+1/e)/2, (e-1/e)/(2*p)
    y = (-a*d/p).exp()
    return y*(g+(d/p-2)*b)-(-4*a).exp()*op(y*(g+(d/p+2)*b))


def multiplier(a, w, d):
    p = 1+w
    t = 1-2/(1+(2*a).exp())-d/p
    q = rows(a, p, t, 0)
    b = [j-k for j,k in zip(rows(a, p, t, 1), q)]
    h = det(b)
    need(abs(h[0])>0)
    vanishes(h-(-4*a).exp()*det(q), ctx.cap)
    P = (q[0]*b[3]-q[1]*b[2])/h
    Q = (-q[0]*b[1]+q[1]*b[0])/h
    H = (q[2]*b[3]-q[3]*b[2])/h
    Z = (-q[2]*b[1]+q[3]*b[0])/h
    T = P*op(P)+Q*op(H)+H*op(Q)+Z*op(Z)
    D = (8*a).exp()
    need((T*T-4*D)[0]>0)
    M = 2*D/(T+(T*T-4*D).sqrt())
    need(M[0].contains(1))
    vanishes(M*M-T*M+D, ctx.cap)
    return M


def generate(N=60):
    """Return alpha0, astar, R and degree 0..N coefficient lists in u.
    This function sets ctx.dps and ctx.cap globally. Keep returned precision
    or set the desired context before further use.
    """
    need(N>=1)
    A, C, R = roots(200+5*N)
    ctx.cap = 2*N+4
    s = S([0, 1])
    u = s*s
    Z = R*u*(2-u)
    G = zeta(A+s)
    need(G[0].contains(0) and G[1]>0)
    G[0] = 0
    a = A+G.reversion()(Z)
    vanishes(zeta(a)-Z, ctx.cap)
    d0 = S([A.tanh()])
    f = cycle(a, s, d0)
    g = cycle(a, s, d0+u)
    k = cycle(a, 2*s, d0)
    for test in (f, g, k):
        vanishes(test, 2)
    p, q = (k[2]-f[2])/3, g[2]-f[2]
    t, h = (k[3]/2-f[3])/3, g[3]-f[3]
    r, o = f[2]-p, f[3]-t
    L = p*h-q*t
    need(abs(L)>0)
    W = (q*o-h*r)/L
    D = (t*r-p*o)/L
    need(W>0)
    w = s*W.sqrt()
    d = d0+D*u
    for j in range(2, N+2):
        f = cycle(a, w, d)
        need(f.prec>=2*j+2)
        r, o = f[2*j], f[2*j+1]/w[1]
        w[2*j-1] = (q*o-h*r)/(2*w[1]*L)
        d[2*j] = (t*r-p*o)/L
    vanishes(cycle(a, w, d), ctx.cap)
    M = multiplier(a, w, d)
    def strip(f):
        vanishes(f, 2)
        return S([f[i] for i in range(2, f.prec)], prec=f.prec-2)
    num, den = strip((1+Z).log()), strip(M.log())
    need(den[0]<0)
    beta = -num/den
    need(beta[0].contains(B(1)/2))
    vanishes(beta*den+num, 2*N+2)
    result = dict(alpha0=A, astar=C, R=R)
    for key, src in [('a',a), ('w2',w*w), ('d',d), ('M',M), ('beta',beta)]:
        need(src.prec>=2*N+1)
        need(all(src[j].contains(0) for j in range(1,2*N,2)), key)
        result[key] = [src[2*i] for i in range(N+1)]
        need(all(x.rad()<B('1e-70') for x in result[key]), key,
             max(x.rad() for x in result[key]))
    return result


def pullback(c, n):
    # A_n is in epsilon = -Z. Lagrange inversion with Z = R*u*(2-u).
    return (-1)**(n+1)*sum(
        k*c['beta'][k]*comb(2*n-k-1, n-k)/2**(2*n-k)
        for k in range(1, n+1))/(n*c['R']**n)


def audit(N=60):
    c = generate(N)
    for key in ('alpha0','astar','R'):
        print('PASS', key, c[key].str(60))
    print('PASS cycle through order', N, 'in u')
    lines = Path(__file__).with_name("rawlog103.log").read_text().splitlines()
    need(len(lines)==25)
    acc = B(0)
    for n in range(1,N+1):
        b = c['beta'][n]
        acc -= n*b
        need(acc>B('.01799'), n)
        A = pullback(c,n)
        need((-1)**n*A>0, n)
        if n<=24:
            label, order, value = lines[n].split(' ',2)
            need(label=='PASS' and int(order)==n and B(value).contains(A), n)
        print('PASS', n, b.str(22), acc.str(18), A.str(24))
    print('PASS all prefix sums > .01799 and first 24 pulled coefficients'
          ' inside rawlog103.log intervals')


if __name__ == '__main__':
    audit()

