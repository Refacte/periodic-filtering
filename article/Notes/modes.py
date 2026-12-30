"""Theorem 55. Independence of all periodic correction monomials through degree four.

No project imports. Use python-flint and assertions. Weighted coefficients
come from a single complex logarithm and integrated binomial polynomials.
The finite Fourier matrix includes analytic alias bounds in each entry.
"""
from fractions import Fraction as Q
from math import comb

from flint import arb, arb_mat, arb_series as S, ctx, fmpq as fq
from flint import fmpq_mpoly_ctx, fmpq_poly

if not __debug__:
    raise RuntimeError("Enable assertions for the certificate")

R = fmpq_mpoly_ctx.get(("x","v"))
x, v = R.gens()
F = x + (x*x + v)*fq(1,2)


def exact_poly(m, top, highest):
    """Return all coefficients through weight top and parameter layer highest."""
    def trim(u):
        return R.from_dict({(i,j):c for (i,j),c in u.to_dict().items()
                            if i+2*j <= top and j <= highest})

    # Integrate (s choose n) on [0,1] to obtain [w^n] w/log(1+w).
    scalars, z = [], fmpq_poly([1])
    for n in range(top+2):
        scalars.append(z.integral()(1))
        z = z*fmpq_poly([-n,1]) / (n+1)
    c = [(-1)**i * scalars[2*i] for i in range(top//2+1)]
    b = [(-1)**i * scalars[2*i+1] for i in range(top//2+1)]
    assert c[4] == fq(-33953,3628800) and c[7] == fq(132282840127,31384184832000)

    # Real part and imaginary part divided by sqrt(v) of (x+i sqrt(v))^n.
    p, q = R.constant(1), R.constant(0)
    log_part, angle = R.constant(0), R.constant(0)
    for n in range(1,top+2):
        p, q = p*x-q*v, p+q*x
        w = fq((-1)**(n+1),n*2**(n-1))
        log_part += p*w
        angle += q*w
    u = trim(sum(a*v**j for j,a in enumerate(c))*angle
             + sum(a*v**j for j,a in enumerate(b))*log_part - 1)
    # Subtract columns of the composition matrix directly.
    diff = [trim(x**i - F**i) for i in range(m+1)]
    table = {}
    for j in range(min(highest,m//2)+1):
        for i in range(1,m+1-2*j):
            a = u[i+1,j]*fq(2,i)
            table[i,j] = a
            u += diff[i] * a * v**j
    residual = {(int(i),int(j)):abs(Q(str(a)))
                for (i,j),a in trim(u).to_dict().items()}
    assert min(i+2*j for i,j in residual) >= m+2
    return table, c, b, residual


class Phase:
    """Direct truncated-series evaluation through v^3."""
    def __init__(self,m=134,n=8192):
        self.m,self.n = m,n
        table,c,b,_ = exact_poly(m,m+2,3)
        y = Q(5,8)
        norm = 4 + sum(abs(Q(str(a)))*y**i *
                       (1+sum(comb(i,k)/(2*y)**k for k in range(4)))
                       for (i,j),a in table.items())
        # Theorem 48 with m+2 replacing 34. This dominates the corresponding
        # bounds for all four Taylor coefficients since 2|x| <= 1.
        A,D,E = 4,64,3072
        K = 2*(m+2)
        mul = (1+2*K*A+2*K**2*A*A+4*K*D+Q(4,3)*K**3*A**3
               +8*K*K*A*D+Q(16,3)*K*E)
        assert n>=32 and m>=32
        err = norm * mul * Q(48,n) * Q(8,n)**(m-6)
        assert err < Q(2,10**314)
        print("Degree, sites, common real tail",m,n,(arb(err.numerator)/err.denominator).str(16))
        self.allowance = arb(0,(arb(err.numerator)/err.denominator).upper())
        self.cs, self.bs = S(c[:4]), S(b[:4])
        self.param = S([0,1])
        self.poly = [S([table.get((i,j),0) for j in range(4)]) for i in range(m+1)]
        left = S([-1])
        for _ in range(n):
            left += (left*left+self.param)/2
        self.negative = self.primitive(left)

    def primitive(self,x):
        inv=1/x
        z=2*sum((-1)**j*self.param**j*inv**(2*j+1)/(2*j+1) for j in range(4))
        h = self.cs*z-self.bs*(x*x+self.param).log()
        a = self.poly[-1]
        for b in reversed(self.poly[:-1]):
            a = a*x+b
        assert h.prec==a.prec==4
        return h+a

    def row(self,t):
        # The level-14 ordinate has Taylor coefficients bounded by one
        # for degrees 1,2,3, using the derivative bounds in Theorem 48.
        y = 2*(t*4096).exp()+arb(-1,1)
        h,k,l = arb(0,1),arb(0,1),arb(0,1)
        for _ in range(14+self.n):
            y = (2*y-1).sqrt()
            h = (h-arb(1)/2)/y
            k = (k-h*h/2)/y
            l = (l-h*k)/y
        y = S([y,h,k,l])
        r = self.primitive(y-1)-self.negative-2*self.n-2
        assert r.prec==4
        u = [r[j]+self.allowance for j in range(4)]
        u[0] += t.log()/arb(2).log()
        return u



def run():
    from itertools import combinations_with_replacement as words

    ctx.prec=1408
    ctx.cap=4
    m=352
    p=Phase()
    rows=[]
    indexes=[a for d in range(5) for a in words(range(4),d)]
    assert len(indexes)==70
    for i in range(m):
        t=(arb(2).log()*i/m).exp()
        u=p.row(t)
        vals=[]
        for a in indexes:
            z=arb(1)
            for j in a:
                z*=u[j]
            vals.append(z)
        rows.append(vals)
    ctx.prec=1376
    mat=arb_mat(rows)
    # Fourier moments in the order 1, cos, sin, cos, sin, ... using no factor two.
    fourier=[[arb(1)/m]*m]
    for j in range(1,36):
        angles=[(arb.pi()*2*i*j)/m for i in range(m)]
        fourier.append([z.cos()/m for z in angles])
        fourier.append([z.sin()/m for z in angles])
    block=arb_mat(fourier[:70])*mat
    assert Q(4*10**112,22**(m-35)) < Q(1,10**307)
    pad=arb(0,arb("1e-307").upper())
    for j in range(70):
        for k in range(70):
            block[j,k]+=pad
    bounds = (("-1.112e-49","-1.111e-49"),
              ("4.063e-411","4.064e-411"),
              ("-2.139e-2111","-2.138e-2111"),
              ("3.223e-8151","3.224e-8151"))
    for d,(lo,hi) in enumerate(bounds,1):
        n=comb(4+d,4)
        det=arb_mat([[block[j,k] for k in range(n)] for j in range(n)]).det()
        print("Degree",d,"moment determinant",det.str(42))
        assert arb(lo)<det<arb(hi)
    print("PASS independence by Fourier moments, degrees one through four")

if __name__=="__main__":
    run()
