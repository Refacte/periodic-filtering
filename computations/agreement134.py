"""Independent signed integer projection versus 6000-bit interval arithmetic.
Also test the full-size even transform against two known analytic functions.
"""
from read134 import two,load,number,B,F,P
from integer134 import Q,inputs,transform,dot
from sample133 import endpoints
from math import factorial
from contextlib import redirect_stdout
import io,json
assert __debug__
def compare():
    p=P("circle134")
    d=load(489,2351,p)
    raw=inputs(p)
    assert [(F(a,Q),F(b,Q)) for a,b in raw]==[(x,y) for x,y,_ in d.values()]
    root,y=transform(raw)
    f=two(d,489,6000)
    for k in range(270,370):
        v=(-1)**k*f(k)
        a=number(F(dot(root,y,k),489*Q*Q))
        assert abs(a-v)<B('1e-1660')
        loss=B('1e-1660')*(2*B.pi()**2*10**7/59)**k/(factorial(k-1)*4503063779)
        assert loss<B('1e-48')
    print('PASS 100 independent Gaussian vs ball Fourier sums, difference < 1e-1660, amplified < 1e-48')
    logs=[tuple(map(int,l.split()[1:])) for l in P("read134.log").read_text().splitlines() if l.startswith("X ")]
    assert [j for j,a,b in logs]==list(range(271,371))
    old=endpoints()
    for n,a,b in logs[:53]:
        lo,hi=old[n-229]
        assert max(a,100*lo)<=min(b,100*hi)
    print('PASS 53 overlapping intervals for two different spatial truncations, n = 271 through 323')
    for i in (0,):
        j=next(r for r in map(json.loads,P('fast134/runs.jsonl').read_text().splitlines()) if r['i']==i)
        from package543 import position
        x,y,_=position(P("fast134")/j['file'],i)
        assert abs(d[i][0]-x)+abs(d[i][1]-y)<F('1e-1200')
    print('PASS shared real angle, degrees 2351 and 4001, position difference < 1e-1200')
def synthetic():
    # Constant and Nyquist data on the even grid. The second input has mass at frequency 372.
    for freq in [0,372]:
        d={i:(F((-1)**(i if freq else 0)),F(0),F(0)) for i in range(373)}
        f=two(d,744,8650)
        r=B(59)/10**7
        for k in range(270,544):
            j=(k-freq)%744
            t=r**j/(2*(j+1))
            tail=r**(j+744)/(1-r**744)
            assert f(k).overlaps(t+B(0,tail))
            assert f(k).rad()<B('1e-2450')
        print('PASS 744-point synthetic frequency',freq,'including the Nyquist endpoint, 274 slots')
    for i in [0,186,372]:
        try:two({j:a for j,a in d.items() if j!=i},744,8650)
        except AssertionError:continue
        raise ValueError('accepted partial grid')
    print('PASS three incomplete synthetic grids rejected')
def end_to_end():
    # Manufactured Fourier modes in memory. No simulated path or ledger.
    from flint import acb as C,ctx
    from read134 import estimate
    ctx.prec=8850
    N=744
    r=B(59)/10**7
    a=2*B.pi()**2
    b=B('4503063780.4878928094')
    goals={270:3,271:4,322:7,369:5,370:8,427:-2,542:3,543:-1}
    amps={k:b*factorial(k-1)*g*(-r/a)**k for k,g in goals.items()}
    def approx(x):
        u,v=x.mid().man_exp()
        return int(u)*F(2)**int(v)
    d={}
    for i in range(N//2+1):
        w=C(2*B(i)/N).exp_pi_i()
        z=r*w
        v=-2*z/(1-z).log()*sum(t*w**k for k,t in amps.items())
        ctx.prec=8500
        x,y=approx(v.real+0),approx(v.imag+0)
        if i in (0,N//2):y=F(0)
        d[i]=(x,y,F('1e-2340'))
        ctx.prec=8850
    with redirect_stdout(io.StringIO()) as out:
        box=estimate(744,4001,d)
    assert set(box)==set(range(270,544))
    for k,(lo,hi) in box.items():
        assert lo<=goals.get(k,0)<=hi and hi-lo<F('1e-7'),(k,lo,hi)
    assert box[543][1]<0<box[542][0]
    print('PASS manufactured full-precision scores for 274 orders including +3 at 542 and -1 at 543')
if __name__=='__main__':
    for k,n,d,cap in [(369,1176,30760,F('2.35e-9')),(543,2001,24620,F('6.10e-36'))]:
        v=9*21000*145*F(197392089*4096*21000,10**7*2450)**k*4200*F(1155000**2,d*d*21000)**n/(factorial(k-1)*4503063779)
        assert v*F('2.006')<cap
        print('PASS uniform signed remainder price',k,cap)
    compare()
    synthetic()
    end_to_end()
