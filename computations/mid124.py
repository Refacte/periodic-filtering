"""Recover the exact proposed dyadics and check the printed midpoint model.
This relies on execution of the cited writer and pinned library algorithms,
including successful tests for the original local residuals. See MidReview124.md.
With --write, create a fresh positions124.csv. Default verifies the existing file.
"""
import hashlib,sys
from fractions import Fraction as F
from pathlib import Path
import flint
from flint import arb as B, acb as C, ctx
from third123 import data,D
if not __debug__:raise RuntimeError("assertions are required")
def arithmetic():
    assert flint.__version__=='0.9.0' and flint.__FLINT_VERSION__=='3.6.0'
    for d,p in [(1176,3910),(1180,3923),(1200,3990)]:
        ctx.dps=d
        assert ctx.prec==p
    # Upper bounds on relative errors of midpoint operations.
    assert 2**3989>10**1200 and 2**3922>10**1180
    rho=F(6381510,10**12)
    assert ((2*rho)**2).denominator%5==0
    assert rho+F('2e-1190') < F('1e-5') and 4096*(rho+F('2e-1190'))<F('.027')
    assert rho/(1-rho)<F('1e-5') and rho-rho*rho/(1-rho)>F('6e-6')
    # The writer enclosures give q bounds, hence a small cancellation.
    assert 5*F('1e-80')*2*rho/F('6e-6') < F('3e-79')
    # Scaled midpoint and real radius inductions, r=1/4096.
    assert F('2e-80')*2*rho > F('2e-85')
    assert F('.027')*F('1e-1199')+6*F('1e-1200')<F('1e-1199')
    assert F('.277')*F('2e-1190')+F('1e-1199')<F('6e-1191')
    rz=F('1e-1190')
    ry=F('1e-1189')
    assert 4*(F('.027')*ry+4096*F('.0001')*rz+4096*ry*rz+6*F('1e-1200'))<ry
    rd=F('5e-1189')
    assert 2*(ry+F('4e-79')*F('1e-1180'))<rd
    assert 2*(F('1e-5')*rd+F('4e-79')*rz+rz*rd+F('5e-84')*F('1e-1180'))<F('1e-1191')
    # Errors on h*(Y-y), 2*z in comparison with the exact inputs.
    eh=F('2e-1190')
    ed=F('6e-1191')+F('4e-79')*F('1e-1180')
    ex=F('1e-5')*ed+eh*F('3e-79')+F('5e-84')*F('1e-1180')
    ev=2*eh+F('2e-5')*F('1e-1180')
    assert ex<F('1e-1195') and ev<F('1e-1184')
    # Central quotient before rounding, magnitude < 5e-80.
    assert ex*10**5+ev*F('5e-80')*10**5 < F('2e-1190')
    assert 4*2**3672<10**1174 and 2*(2*rz+F('2e-5')*F('1e-1180'))<F('1e-1179')
    assert 4*2**3672<10**1106 and 2**3701>10**1113
    assert 2*F('1e-1190')+F('5e-80')*(F(1,2**3701)+10*F('1e-1180'))<F('3e-1190')
    # Decimal rendering at 1114 significant digits.
    assert F(1,2**300)<F('1e-88') and F('1e-79')<F(1,2**250)
    assert int(1114*3.32192809488736+30)==3730
    assert sys.maxsize==2**63-1
    assert (5**1250).bit_length()<3730
    assert F('1e-79')*(F(1,2**3726)+F('2e-1113'))+F('1e-1190')<F('2e-1190')
    assert F('5e-1190')<F('1e-1189')
    print('PASS real division >=3702 bits, nonaxis inverse at 3923 bits and center error <1e-1189')
def value(q):return B(q.numerator)/q.denominator
def recover():
    pts,coeff=data()
    assert sum(abs(c)*F(1,4096)**j for j,c in enumerate(coeff) if j)<F('.00007')
    assert sum(j*abs(c)*F('1e-5')**(j-1) for j,c in enumerate(coeff) if j)<F('.277')
    assert sum(abs(c)*F(1,4096)**j for j,c in enumerate(coeff))<2
    pts=[(F(u,D),F(v,D)) for u,v in pts[:215]]
    nonzero=[abs(c) for u,v in pts for c in (u,v) if c]
    assert len(nonzero)==429 and min(nonzero)>F('6e-88') and max(nonzero)<F('3e-80')
    assert all((c*10**1191).denominator!=1 for c in nonzero)
    assert F('2.1e-80')<pts[0][0]<F('3e-80') and pts[0][1]==0
    # Robustness of scaling, with the exact rendered input exponents.
    ctx.prec=26
    for e in range(-300,-249):
        t=1119-e*(B(2).log()/B(10).log())
        assert 1191<t<1219
    ctx.dps=1300
    row=[value(c) for c in coeff]
    assert all(x.is_exact() for x in row)
    entries=['node,real_integer,real_exponent,imag_integer,imag_exponent']
    prec=3910
    err=B(0,'1e-1189')
    rho=B(6381510)/10**12
    gap=B(1)
    checks=0
    samples=[]
    centers=[]
    for i,(u,v) in enumerate(pts):
        z=rho*C(2*B(i)/429).exp_pi_i()
        h=-(1-z).log()
        assert i==0 or (abs(z.real)>B('1e-8') and abs(z.imag)>B('1e-8'))
        y=C(0)
        for c in reversed(row):y=y*z+c
        center=C(value(u),value(v))
        ball=y+2*z*(center+C(err,err if i else 0))/h
        pair=[]
        for k,w in enumerate((ball.real,ball.imag)):
            if i==0 and k==1:
                assert w.is_zero()
                pair.append((0,0))
                continue
            e=int((abs(w).log()/B(2).log()).floor().unique_fmpz())+1
            assert B(2)**(e-1)<abs(w)<B(2)**e
            a=e-prec
            step=B(2)**a
            gap=gap.min(step)
            units=w/step
            t=int(units.unique_fmpz())
            assert abs(units-t)<B('.001') and 2**(prec-1)<=abs(t)<2**prec
            pair.append((t,a))
            checks+=1
        x=C(*(B(n)*B(2)**a for n,a in pair))
        assert x.is_exact() and ball.contains(x)
        q=h*(x-y)/(2*z)
        # Independently evaluate the true proposal at this unique grid point.
        assert abs(q-center)<B('1e-1190')
        entries.append(','.join(map(str,[i,*pair[0],*pair[1]])))
        samples.append(q)
        centers.append(center)
    assert checks==429 and gap>B('1.39e-1185')
    buf=('\n'.join(entries)+'\n').encode('ascii')
    path=Path('positions124.csv')
    if sys.argv[1:]==['--write']:
        with path.open('xb') as f:f.write(buf)
    else:assert not sys.argv[1:]
    assert path.read_bytes()==buf
    print('PASS 429 nonzero dyadics and the real-axis zero, minimum spacing',gap.str(8))
    print('PASS exact position reconstruction',hashlib.sha256(buf).hexdigest())
    return samples,row,centers
def frame():
    from chain117 import unpack
    from flint import arb_series as S
    f=Path("chain117.json").read_bytes()
    assert hashlib.sha256(f).hexdigest()=='6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'
    row,_=unpack(f)
    ctx.prec=340
    ctx.cap=230
    a=S([v*32**j for j,v in enumerate(row[0].coeffs())])
    c=1-2/(1+(2*a).exp())
    p,q=c[0].mid(),(c[0]-2*a[0]).mid()
    assert p.is_exact() and q.is_exact()
    ns={}
    s=Path('infinity100.py').read_text()
    exec(s[:s.index("print('PASS transformed")],ns)
    axis=ns['a']
    assert abs(p-axis.tanh())+abs(q-axis.tanh()+2*axis)<B('1e-95')
    def norm(T):
        x,y,u,v=T
        return max(abs(q*x-u)+abs(q*y-v),abs(u-p*x)+abs(v-p*y))/abs(q-p)
    charge=norm(ns['P0'])+B('.024')*norm(ns['P1'])
    assert charge<B('1.361197')
    print('PASS finite dyadic frame charge',charge.str(10))
def audit(samples,row,centers):
    # Independent normalization via acb DFT of balls freshly evaluated from the
    # unique positions, retaining the old noise comparison for the gauge.
    from math import factorial
    from project122 import bounds,ff
    ctx.dps=1300
    r=B(6381510)/10**12
    a=4096*r
    RR=B('0.202895118378028313227956117889631423226642102991373220785019','1e-60')
    den=B('4503063780.4878928094','1e-8')*226*227
    fft=C.dft(samples+[q.conjugate() for q in samples[:0:-1]])
    old=C.dft(centers+[q.conjugate() for q in centers[:0:-1]])
    assert len(fft)==len(old)==429
    t={}
    X={}
    rem={}
    oldnoise=B('1.45e-1106') # >= sqrt(2) times the original coordinate radius
    assert B(2).sqrt()*(B('1.02e-1106')+B('1e-1190'))<oldnoise
    alias=B('2e-55')*a**429/(1-a**429)
    # Evaluate the actual bounded sum of products independently, adding the
    # local price and terminal price by a descending affine recurrence.
    J,M=2450,21000
    ctx.dps=120
    charge=4*B('1e-1150')
    for j in range(M-1,J-1,-1):
        g=1+B('2.64')/(j-32)+B('1.75')/2**17+B('.05')/J
        charge=g*charge+B('1.11')**2*B('1e-1130')
    dJ=B('1.4')*charge
    dO=3000*B('1e-1130')
    dF=B('1e-1120')
    total=88000*dJ+77000000*dO+B('4.008')*dF+8*dJ.max(dO).max(dF)
    print('PASS descending affine transport debit',total.str(8))
    assert total<B('7.75e-1119')
    ctx.dps=1300
    for k in range(25,251):
        n=k+1
        assert fft[k].imag.contains(0)
        w=(-1)**k*(fft[k].real/429/r**k+
                   sum(x/(n-l) for l,x in enumerate(row[:n]))/2)
        def error(s):
            cutoff=(B(M)/J)**(k+33)*10**9*M*(B(s)/(B('.0259')*B(M).sqrt()))**2002
            return 4096**k*(alias+cutoff*18*(k+1)*88008/B('.81'))
        if n<=247:
            # Same original price including the last orders, with an
            # isotropic point-noise allowance for a direct FFT.
            assert old[k].imag.contains(0)
            wc=(-1)**k*(old[k].real/429/r**k+sum(x/(n-l) for l,x in enumerate(row[:n]))/2)
            t[n]=-n*B(n).sqrt()*RR**n*(wc+B(0,oldnoise/r**k+error('1.187')))
        if n>=245:
            err=total/r**k+error('1.156')
            lo=B('.15060864')/(n*B(n).sqrt()*RR**n)
            hi=B('.15443108733')/(n*B(n).sqrt()*RR**n)
            x=(w+B(0,err)+lo.union(hi))*(2*B.pi()**2)**k/(den*factorial(n-4))
            X[n]=x
            m=n-2
            rem[m]=x*226*227/(m*(m-1))-bounds(m)[0]
    assert all(t[n]>B('.165') for n in range(26,229))
    assert all(t[n]<B('-.013') for n in range(231,248))
    for n,v in [(229,159082212894437),(230,107132104572872)]:
        assert v<t[n]*10**15<v+1
        print('PASS gauge',n,t[n].str(18))
    for n,lo,hi in [(247,'29.69212','29.69213'),(248,'29.39489','29.39491'),(249,'29.105','29.107'),(250,'22.09','35.56')]:
        x=X[n]
        assert B(lo)<x<B(hi)
        print('PASS independent signs',n,x.lower().str(10),x.upper().str(10))
    assert X[251].contains(0)
    for m,lo,hi in [(245,'.81505','.81507'),(246,'.77409','.77411'),(247,'.7349','.7359')]:
        assert B(lo)<rem[m]<B(hi)
        u=(ff(m,11)*rem[m]-ff(m-2,11)*rem[m-2])/(2*ff(246,10))
        assert -2<u<0
    print('PASS last three anchors and increments with narrower uniform complex charge')
if __name__=='__main__':
    arithmetic()
    frame()
    audit(*recover())
