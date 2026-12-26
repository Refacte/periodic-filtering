"""Audit tests for the real fold and coefficient enclosures of Theorem 94.

Run in the package root with Python 3.12 and python-flint 0.9.0.
See Tail-review104.md for hypotheses, notation, and dependency limits.
"""
from flint import arb as R, arb_series as P, ctx
import constant103 as c
import psecond103 as scale


def need(condition):
    if not condition:
        raise ArithmeticError('fold audit failed')


def terminal():
    # The displayed envelopes decrease after the indicated normalization.
    x = R(100)
    e = 3*R('1e-17')*(36/(x+20))**20
    need(R('2.5')*3000*e < R('.01'))
    need(3*3000*e*(2+5/x)*x < 1)
    need(23/(1+23/x) > 12)
    d = R('1.81e-22') + 305*R('4e-25')*x.sqrt()
    q = 2*1000*R('3e-25')*x*(20*(x+1).sqrt()+2)
    need(3*(d+q)/x**2 < R('4e-21'))
    need(21/(1+21/x) > R(120)/7)
    print('PASS terminal supersolutions and decreasing scalar envelopes')


def targets(y, slope, k):
    need(c.rho.overlaps(scale.rho) and c.rhop.overlaps(scale.rhop))
    b = c.drift['gamma0']-c.drift['gamma']/2
    coeff = [c.rho**2/8, c.rho*(b+y)/4-(c.rhop+c.rho/2)/2, (b+y)**2/8+k]
    values = [
        '-.276238429975419027368281295126049723557',
        '.301495508838883900638210149703336386269',
        '.442242507646839355702076024556739996535',
        '.961080868284426707724891929121518918772',
        '.591877341361063282457658002216771825443']
    need(abs(y-R('1.821343053479276515829064037730827029239002918')) < R('1e-46'))
    for v, t in zip([slope, k]+coeff, values):
        need(abs(v-R(t)) < R('1e-38'))


def both(net, n, rad):
    y, slope, k = c.certify(net, n, R(rad))
    need(all(y.contains(c.anchor+s*R(rad)) for s in (-1, 1)))
    targets(y, slope, k)
    x, _, _, _, dy, dh = c.transport(net, y, n)
    _, d, _ = c.stat(c.tc, c.delay(x)[0])
    t = c.tc + R(0, abs(d).upper()/2)
    sy, sh = c.envelope(t, x, dy, dh)
    need(sy < R('-.099'))
    slope2 = -sh/sy
    k2 = scale.k0-y/4-slope2/2
    targets(y, slope2, k2)
    print('PASS all six targets separately at length', n, 'in both orders')


# Alternative assembly using elementary power series for directional derivatives.
# Scale the second components by alpha^-2 before differentiation, even off shell.
def rows(a, t, alpha, delayed):
    pos, neg = alpha.exp(), (-alpha).exp()
    chi = (pos-neg)/(pos+neg)
    w = 1+a
    u = (alpha*w).exp()
    v = 1/u
    z = (alpha*t).exp()/2
    e = z*(u+v)
    b = z*(u-v)/w
    if delayed:
        return ((2-chi)*a+w*t, -(-4*alpha).exp()*(e+(chi+2-t)*b)/alpha**2)
    return ((2+chi)*a-w*t, (e+(chi-2-t)*b)/alpha**2)


def part(x, delayed, k):
    arg = [P([v, int(i == k)]) for i, v in enumerate((*x, c.alpha))]
    z = rows(*arg, delayed)
    need(all(p.prec >= 2 for p in z))
    return tuple(p[1] for p in z)


def jac(x, delayed):
    a, b = part(x, delayed, 0)
    t, v = part(x, delayed, 1)
    return a, t, b, v


def initial(y, n):
    x = y+n
    need(x > 100 and n % 2 == 1)
    u, _, frame = c.coord(y, n)
    # Differentiate the implicit coordinate using the series of y(u,h).
    ux = u/(u-c.rho)
    uh = (u**2/2-c.rho*u+scale.rhop*u.log())*ux

    def evaluate(du, mesh):
        v = -P([u, du]).rsqrt()
        ans = []
        for f, g in zip(c.polys, c.variations):
            s = P([])
            for a, b in zip(f[::-1], g[::-1]):
                s = s*v+P([a, b if mesh else 0])
            need(s.prec >= 2)
            ans.append(s)
        return [z[0] for z in ans], [z[1] for z in ans]

    z, dy = evaluate(ux, False)
    _, dh = evaluate(uh, True)
    decay = (25/x)**30
    z, e = c.start(frame, z, R('3e-25')*x*decay)
    # Use the original (looser) terminal allowances for the independent run.
    err = R('3e-19')*x**3*decay
    return frame, z, e, c.mv(c.inv(frame), c.ball(dy, err)), c.mv(c.inv(frame), c.ball(dh, err))


def propagated(net, y, n, derivatives):
    ctx.cap = 2
    q, x, err, dy, dh = initial(y, n)
    chain = []
    for j in range(n-1, 0, -1):
        z = c.proposal(y+j, j, x)
        f, coarse = c.rough(net, y, j)
        wide = [v.union(w) for v, w in zip(z, coarse)]
        after = c.ball(x, c.norm(q)*err)
        v = jac(after, True)
        data = c.add(rows(*z, c.alpha, False), rows(*x, c.alpha, True))
        l = c.inv(c.mul(jac(wide, False), f))
        newerr = (c.mag(c.mv(l, data))+c.norm(c.mul(c.mul(l, v), q))*err).upper()
        need(newerr < R('1e-8'))
        now = c.ball(z, c.norm(f)*newerr)
        if derivatives:
            # Compose a homogeneous 3 by 3 affine map in adjacent balanced pairs below.
            k = c.inv(c.mul(jac(now, False), f))
            b = c.add(part(now, False, 2), part(after, True, 2))
            chain.append((tuple(-a for a in c.mul(c.mul(k, v), q)),
                          c.scale(-c.a0, c.mv(k, b))))
        q, x, err = f, z, newerr
    need(q == c.I)
    if not derivatives:
        return now
    chain.reverse()
    while len(chain) > 1:
        pairs = []
        for (a, b), (d, e) in zip(chain[::2], chain[1::2]):
            pairs.append((c.mul(a, d), c.add(c.mv(a, e), b)))
        chain = pairs + (chain[-1:] if len(chain) % 2 else [])
    m, g = chain[0]
    return now, c.mv(m, dy), c.add(c.mv(m, dh), g)


def residual(t, x, alpha):
    g, w = rows(*x, alpha, True)
    u = alpha.exp()
    chi = (u*u-1)/(u*u+1)
    a = (t-g)/(2+chi-t)
    return rows(a, t, alpha, False)[1]+w


def center(x):
    ctx.cap = 3
    r = residual(P([R('.88')+R(0, '.0021'), 1]), x, c.alpha)
    need(r.prec >= 3 and 2*r[2] > 2)
    p = residual(P([c.tc, 1]), x, c.alpha)
    need(p.prec >= 3 and abs(c.tc-R('.88')) < R('.002'))
    return p[0], p[1]


def alternative(net, n, width):
    w = R(width)
    y = c.anchor+R(0, w)
    need(y > R(233)/128 and y < R(233)/128+R('.002'))
    for s in (-1, 1):
        need(y.contains(c.anchor+s*w))
        x = propagated(net, c.anchor+s*w, n, False)
        v, d = center(x)
        need(-s*v > d**2)
    x, dy, dh = propagated(net, y, n, True)
    _, d = center(x)
    t = c.tc+R(0, abs(d).upper()/2)
    ctx.cap = 2

    def deriv(v, rate):
        p = residual(t, [P([a, b]) for a, b in zip(x, v)], P([c.alpha, rate]))
        need(p.prec >= 2)
        return p[1]

    sy, sh = deriv(dy, 0), deriv(dh, c.a0)
    need(sy < R('-.099'))
    slope = -sh/sy
    k = scale.k0-y/4-slope/2
    targets(y, slope, k)
    print('PASS scaled series, balanced products, odd length', n)
    print('PASS slope', slope.str(47), 'K', k.str(47))


if __name__ == '__main__':
    terminal()
    c.tiles.setup()
    ctx.prec = 405
    net, ns = c.tiles.cart(1)
    need(sum(ns) == 1739)
    c.tiles.collar(net)
    ctx.prec = 450
    both(net, 640, '1e-48')
    both(net, 850, '1e-50')
    ctx.prec = 520
    alternative(net, 1001, '1e-51')
