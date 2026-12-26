"""Stress tests of the finite extraction and the full norm certificate.
Python 3.12, python-flint 0.9.0, from the package root. See Signs104.md.
"""
from fractions import Fraction as Q
from flint import arb as B, arb_series as S, ctx
import cycle104 as cy
import rawlog103 as physical
import signs104 as w

need=w.need

def reversed_rows(c):
    raw=physical.raw(24)
    ctx.cap=25
    beta=S([B(1)/2]+[-cy.pullback(c,n) for n in range(1,25)])
    rows=[S([1]),S([])]
    pivots=[Q(0),Q(0)]
    zeros=0
    for k in range(2,26):
        M=2*k+1
        C=S([1])
        value=raw[k]
        c0,cp,d=Q(1),Q(0),Q(0)
        for i in range(1,k+1):
            C=C*(M-(i-1)/beta)/i
            value=value-rows[k-i]*C*(M-2*i)/M
            a=Q(M-2*(i-1),i)
            c0,cp=c0*a,cp*a+c0*Q(4*(i-1),i)
            d-=(pivots[k-i]*c0+(cp if i==k else 0))*Q(M-2*i,M)
        need(d==Q((-1)**(k+1)*2**k,k*(k-1)),k)
        pivots.append(d)
        need(value.prec>=25)
        for i in range(k):
            need(value[i].contains(0) and value[i].rad()<B('1e-80'),k,i,value[i])
            zeros+=1
        rows.append(value)
    need(zeros==324)
    print('PASS',zeros,'inverse composition equations from physical data and cycle beta')
    print('PASS all 24 inverse pivots over exact rationals')

def repeat(c):
    ctx.prec=1100
    w.N=912
    w.scale=B(251)/250
    p,R=w.root()
    s=w.critical()
    center=s+B(0,B(2)**-250)
    need(p.contains(c['astar']) and R.contains(c['R']) and center.contains(c['alpha0']))
    x,a,k=w.trial(R,w.N)
    x,a,k=w.mid(w.even(x)),w.mid(w.odd(a)),w.mid(w.even(k))
    y=w.mid(w.even(w.shift(w.mult(x,a,k).log(),2)))
    ctx.cap=w.N
    rho=w.scale**2
    w.u=w.T(w.P([0,0,rho]))
    z=w.u*(2-w.u)*R
    X,l=w.solvez(center,p,z,w.zmodel(x))
    A,K=w.solvec(X,center,w.zmodel(a),w.zmodel(k))
    beta=w.solvemy(X,A,K,l,w.zmodel(y))
    for name,m in [('a',X),('w2',A*A),('d',K*(1-A*A)),('beta',beta)]:
        for j,v in enumerate(c[name]):
            ball=(m.p[2*j]+B(0,m.e))/rho**j
            need(ball.contains(v),name,j)
    print('PASS 244 inclusions across the two cycle computations')
    err=beta.e/(rho-1)
    v=B(0)
    for j in range(1,w.N//2):
        v-=j*beta.p[2*j]/rho**j
        need(v-err>B('.01799') and v+err<B('.479'))
    need(err<B('1e-18'))
    print('PASS 455 prefixes and infinite continuation at scale 251/250')
    print('PASS repeated limit',(v+B(0,err)).str(23))
    w.shape(beta.p,beta.e,rho)

if __name__=='__main__':
    c=cy.generate(60)
    reversed_rows(c)
    repeat(c)
