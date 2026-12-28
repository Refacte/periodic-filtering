"""Run from an edition root with assertions. No arguments = proof checks and synthetic data.
With a directory argument read 215 separately verified grid121.py transcripts in UTF-8.
This parser does not authenticate or replace the independent replays."""
from pathlib import Path
import sys,math
sys.path.insert(0,str(Path.cwd()))
from flint import arb as B,acb as C,ctx,fmpq
from recover119 import get
from reconstruct121 import parse
import gauge116
if not __debug__:raise ValueError("enable assertions")
N=429
K=245
slots=range(228,K+1)
def counts():
    # delta = requested slot error divided by the cap 2e-55.
    for p,n,m,e in [(808,2899,142305849,679),(850,1627,93340886,679),
                    (875,1290,72617264,679),(940,838,37776341,679),
                    (1000,634,20714022,679),(1117,429,6381510,679),
                    (1250,314,1678957,679),(1450,230,247648,679),
                    (1117,341,3637049,623)]:
        k=229
        a=fmpq(m*4096,10**12)
        u=fmpq(7,10**(p-75))
        delta=fmpq(15,4*10**e)
        assert 0<a<1 and 0<delta<fmpq(1,100)
        t=a**n
        assert u/a**k+t/(1-t)<delta
        h=n-1
        if h>k:
            # Integer comparison of (min_a [a^h + u/a^k])^(h+k)
            # with (1.001 delta)^(h+k), with common powers of 10 cancelled.
            b=h+k
            x=e*b-(p-75)*h
            assert (4000*b)**b*7**h*10**max(0,x) > 15015**b*h**h*k**k*10**max(0,-x)
        else:assert h==k
        print('PASS exact sample count',p,n,m,'delta 3.75e-'+str(e))
def weight(k):
    b=B('4503063780.4878928094','1e-8')
    return (2*B.pi()**2*4096)**k/(math.factorial(k-3)*226*227*b)
def eta(k):
    return (B(21000)/2450)**(k+33)*10**9*21000*(B('1.187')/(B('.0259')*B(21000).sqrt()))**2002
def lift(k):return B(2)*(k+1)*9*88008/B('.81')
def cutoff(k):return weight(k)*lift(k)*eta(k)
def radius():return B('6381510e-12')*4096
def tail():return B('2e-55')*radius()**N/(1-radius()**N)
def check(y):
    assert all(q.rad()==0 for q in y) and len(y)==63
    assert sum(abs(c)/B(4096)**j for j,c in enumerate(y))<B('1.83')
    assert 320-8>K+1 and (320-33-K)*(2450-10)>10*2450
    assert B('1.5e10')*(B('4e-48')+B('1e-55'))<B('1e-37')*(1-B('1e-9'))
    assert 9*eta(K)<B('1e-56')
    assert 2*(K+1)*B('1.5e10')/B('.81')<B('1e13')
    assert 18*eta(K)*B('1e13')<B('1e-600')
    for k in slots:
        c=cutoff(k)
        t=weight(k)*tail()
        noise=weight(k)*B('2.04e-1106')/radius()**k
        assert c<B('1.33e-5') and t<B('1e-19') and noise<B('.000526')
        assert c+t+noise<B('.00054')
        if k<=244:
            assert c+t+weight(k)*B('2e-1104')/radius()**k<B('4.1e-6')
        if k in [228,229,244,245]:
            print('PASS slot',k,'cutoff',c.str(6),'alias',t.str(6),'sample',noise.str(6))
def extract(data):
    if set(data)!=set(range(215)):raise ValueError('incomplete circle')
    a=radius()
    v=[data[0].real for k in slots]
    for i in range(1,215):
        step=C(-B(2*i)/N).exp_pi_i()
        term=step**228
        for t in range(len(slots)):
            v[t]+=2*(term*data[i]).real
            term*=step
    for k,total in zip(slots,v):
        q=total/(N*a**k)+B(0,tail())
        yield k,q
def signed(data,y,gauge):
    for k,p in extract(data):
        j,v,_=gauge[k-228]
        assert j==k-3
        trial=sum(y[l]/(k+1-l) for l in range(len(y)))/(2*4096**k)
        x=v+(-1)**k*weight(k)*(p+trial)+B(0,cutoff(k))
        assert x.is_finite()
        yield k+1,x
def sample(text,i):
    x=parse(text,i)
    if max(x.real.rad(),x.imag.rad())>=B('1.02e-1106'):
        raise ValueError('recheck with narrower enclosures for 18-slot claim')
    return x
def source():
    y,*_=get()
    values=gauge116.verify(*gauge116.gauge())
    ctx.dps=1260
    return y,values
def test():
    counts()
    y,values=source()
    check(y)
    for i,f in [(0,'grid121.log'),(107,'imag121.log')]:
        x=sample(Path(f).read_text(encoding='utf-8-sig'),i)
        print('PASS representative',i,x.str(10))
    # Plant 18 normalized signs and backwards-oriented aliases in much larger low modes.
    # Compute the fixture independently in the original epsilon units.
    data={}
    scale=(2*B.pi()**2)
    terms=[]
    for n in range(229,247):
        mu=scale**(n-1)/math.factorial(n-2)*(n-2)*(n-3)/(226*227)/B('4503063780.4878928094')
        trial=sum(y[j]/(n-j) for j in range(63))/2
        want=500*(-1)**(n//3)
        v=values[n-229][1].mid()
        terms.append((((-1)**n*(v-want)/mu-trial)/4096**(n-1)).mid())
    for i in range(215):
        z=radius()*C(B(2*i)/N).exp_pi_i()
        q=B('1e-80')+z**8*B('7e-79')
        high=z**N*B('6e-57')
        f=C(0)
        for c in reversed(terms):f=f*z+c+high
        q+=z**228*f
        data[i]=C(q.real+B(0,'1.01e-1106'),q.imag+B(0,'1.01e-1106'))
    vals=list(signed(data,y,values))
    assert len(vals)==18
    for n,x in vals:
        if n in [229,230,245,246]:print('fixture',n,x.str(15))
        assert x.contains(500*(-1)**(n//3)) and x.rad()<B('.00054')
    print('PASS synthetic signed orders 229 to 246 including aliases, gauge and dyadic trial')
    del data[107]
    try:list(signed(data,y,values))
    except ValueError:pass
    else:raise ValueError('missing node accepted')
    print('PASS incomplete samples rejected. No physical signs asserted.')
def physical(folder):
    y,vals=source()
    check(y)
    data={i:sample((folder/f'node-{i}.log').read_text(encoding='utf-8-sig'),i) for i in range(215)}
    for n,x in signed(data,y,vals):
        print('conditional signed order',n,x.str(23),'positive' if x>0 else 'negative' if x<0 else 'undetermined')
if __name__=='__main__':
    if len(sys.argv)==1:test()
    elif len(sys.argv)==2:physical(Path(sys.argv[1]))
    else:raise ValueError('at most one grid directory argument')
