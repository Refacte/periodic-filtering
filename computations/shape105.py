"""Sharp errors for the normalized logarithmic coefficients.
Python 3.12 with python-flint 0.9.0. Read Shape-review105.md.
Uses the absolute series enclosure of signs104.py but not its shape test.
"""
import signs104 as w
from flint import arb as B, arb_series as Poly, ctx
from math import prod, comb

def need(ok, *info):
    if not ok:
        raise ArithmeticError(info)


def acquire():
    # Only use the base model of D(u), no sign or shape decisions.
    ctx.prec = 1100
    w.N = 880
    w.scale = B(201)/200
    p,R = w.root()
    s = w.critical()
    c = s + B(0, B(2)**-250)
    x,a,k = w.trial(R,w.N)
    x,a,k = w.mid(w.even(x)), w.mid(w.odd(a)), w.mid(w.even(k))
    y = w.mid(w.even(w.shift(w.mult(x,a,k).log(),2)))
    for f,r in [(x,0),(a,1),(k,0),(y,0)]:
        need(all(i%2==r or v==0 for i,v in enumerate(f.coeffs()[:w.N])))
    ctx.cap = w.N
    eta = w.scale**2
    w.u = w.T(w.P([0,0,eta]))
    z = w.u*(2-w.u)*R
    X,l = w.solvez(c,p,z,w.zmodel(x))
    A,K = w.solvec(X,c,w.zmodel(a),w.zmodel(k))
    beta = w.solvemy(X,A,K,l,w.zmodel(y))
    need(beta.e < B("3.2e-24"))
    co = [beta.p[2*j]/eta**j for j in range(w.N//2)]
    need(len(co)==440 and sum(abs(v)*eta**i for i,v in enumerate(co))+B("3.2e-24")<2)
    return co,B("3.2e-24"),eta


def bound(e,eta,j):
    return (e * (j / (eta.log()*B(1).exp()))**j).upper()


def derivative(p,j):
    return [v*prod(range(i-j+1,i+1)) for i,v in enumerate(p) if i>=j]


def shape(p,e,eta):
    M = 550
    ctx.cap = M+1
    c = [B(0)] + [B(comb(2*m,m))/(4**m * (2*m-1)) for m in range(1,M+1)]
    u = Poly(c)
    need(u.valuation()==1)
    C,rows = [],[]
    for r in range(5):
        err = bound(e,eta,2*r+1)
        center = -sum(derivative(p,2*r+1))
        C.append(center + B(0,err))
        s = Poly(derivative(p,2*r))(u)
        need(s.prec>=M+1)
        row = [None]*(r+1)+[-s[m]/c[m]+B(0,err) for m in range(1,M+1)]
        rows.append(row)
        print('PASS r',r,'C_r',C[-1].str(17),'error',err.str(6))
    V,D,E,F,G = rows
    # A direct composition with u(x). Intersections are consistency tests.
    for r in range(4):
        for n in range(r+2,M+r):
            k = n-r
            need(((rows[r][n+1]-rows[r][n])*(2*k-3)*(2*k-1)
                  -rows[r+1][n]).contains(0),r,n)
    print('PASS',4*(M-2),'finite difference overlaps')
    need(B('.2476') < C[0] < B('.2477'))
    need(B('.0245') < C[1] < B('.0246'))
    need(B('-.00816') < C[2] < B('-.00815'))
    need(B('-1.827') < C[3] < B('-1.826'))
    need(B('-114') < C[4] < B('-112'))
    # Beyond M, transfer the entire polynomial at u=1. All even powers vanish.
    # h is the derivative order of the polynomial before substitution.
    h=8
    diff = derivative(p,h)
    need(2*M>len(diff)-1)
    J = (len(diff)-2)//2
    rem = B(0)
    denominator = 1
    for j in range(1,J+1):
        denominator *= 2*j*(2*M-2*j-1)
        need(denominator>0)
        rem += abs(sum(derivative(diff,2*j+1))) / denominator
    need(J==215 and rem<B('4.4'))
    need(C[4]+rem < -107)
    print('PASS all m >=',M,'odd-power remainder',rem.str(9),
          'degree',len(diff)-1,'coefficient upper bound below -107')
    need(G[21]>0 and all(v<0 for v in G[22:]))
    need(F[22]<B('-.80') and F[18]>0 and all(v<0 for v in F[19:23]))
    need(E[22]<B('.009') and E[51]>0 and E[52]<0)
    need(B('.024')< D[22] <B('.026'))
    print('PASS G negative from n=22, F negative from n=19')
    print('PASS E crosses zero at',E[51].str(7),E[52].str(7))
    # Direct tests for the remaining finite portion of Theorem 98.
    need(V[1]>B('.38') and 0<V[2]<B('.081'))
    need(all(B('.20')<v<B('.34') for v in V[3:12]))
    need(V[10]>B('.24'))
    for n in range(1,10):
        need((-1)**n*(V[n+1]-V[n])>0)
    for n in range(2,11):
        t=(c[n-1]*V[n-1])*(c[n+1]*V[n+1])-(c[n]*V[n])**2
        need(t<0 if n in (3,5) else t>0)
    for n in range(10,23):
        need(B('.021')<D[n]<B('.034'))
        if n>=12:
            need(n*abs(D[n]-C[1])<B('.011'))
    print('PASS early extrema, reversals, convexity exceptions and old D bounds')
    for n in range(11,23):
        T1 = B(1)/(2*(2*n-3))
        T2 = T1/(4*(2*n-5))
        T3 = T2/(6*(2*n-7))
        # Independent scale comparison from fractional powers.
        for j,T in enumerate((T1,T2,T3),1):
            h = prod(range(2*j+1,2*j+1-2*n,-2))
            exact = B((-1)**(n+j+1)*h)/(2**n*prod(range(1,n+1))*c[n])
            scale = prod(range(1,2*j+2))*T
            need((exact-scale).contains(0),n,j)
        z = V[n]-C[0]+C[1]*T1
        y = z-C[2]*T2
        scaled = abs(z)*2*n*(2*n-3)
        if n==11:
            need(y > -C[3]*T3 and scaled > -C[2]/8)
        else:
            need(0 < y < -C[3]*T3 and scaled < -C[2]/8)
            need(z>0 if 13<=n<=18 else z<0)
        if n in (11,12,18,19):
            print('PASS n',n,'first residual',z.str(10),'third scale',(y/T3).str(7))
    print('PASS best constants',(-C[2]/8).str(11),(-C[3]).str(8),
          'both thresholds n=12')


if __name__=='__main__':
    shape(*acquire())
    print("PASS weighted norm < 2 for growing truncation")
