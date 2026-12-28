"""Independent h-moment evaluation for Theorem 144. Run in the edition root.

The exact basis identities use no return data. The numerical pass starts with
the saved projected-return inputs, not the endpoint output coefficients. It
does not recheck the long implicit orbits. For those run multi115.py.
"""
from math import factorial as fac, comb
import hashlib,json,re
from pathlib import Path
from flint import arb as R, acb as Z, acb_series as S, fmpq as Q, fmpq_series as F,ctx
from prefix114 import initial

if not __debug__:
    raise RuntimeError('Enable assertions')

K=10
def drop(x):
    # one extra slot on input ensures the divided series reaches degree 10
    assert x.prec>=K+2 and x[0]==0
    return F([x[i] for i in range(1,K+2)],prec=K+1)

def kernels():
    ctx.cap=K+2
    h=F([0,1])
    e_over_h=F([Q((-1)**i,fac(i+1)) for i in range(K+2)])
    h_over_e=F([Q(1,i+1) for i in range(K+2)]) # in epsilon
    D=drop(1/e_over_h-1) # in h
    d=drop(1-1/h_over_e) # in epsilon
    ctx.cap=K+1
    P=(-h).exp()/e_over_h**2
    assert D[0]==d[0]==Q(1,2)
    # Strip the common exp(a/2). Test each h^m and each a^v coefficient.
    tests=0
    dh=[D**i for i in range(K+1)]
    for m in range(K+1):
        for v in range(K+1):
            f=P*h**m*(D-Q(1,2))**v
            g=h_over_e*(h*h_over_e)**m*(d-Q(1,2))**v # variable now epsilon
            assert min(f.prec,g.prec)>=K+1
            for j in range(K+1):
                # Multiply both sides by v!, no division by an uncertain pivot.
                lhs=sum(comb(j,u)*(f*dh[u])[j-u] for u in range(j+1))
                assert lhs==g[j],(m,v,j,lhs,g[j])
                tests+=1
    print('PASS',tests,'exact h-moment identities, all amplitude monomials and endpoint powers')
    return P,D

def constants():
    # All transcendental comparisons below use real balls, including pi.
    ctx.prec=360
    n=R(5000)
    xi=R(2)**-24
    pi=R.pi()
    assert R('1.001')*R('2.1')*R('1.005')*5000*xi < R('.00064')
    tiny=R('.00064')
    assert (tiny+2/(R('.995')*56))/(1-tiny)<R('.037')
    assert (R('.01')+2*xi*(R(56).log()+pi)+2*tiny/(1-tiny))/56+tiny/(1-tiny)<R('.001')
    assert R('1.005')/R(56).sqrt()<R('.135')
    assert R('1.005')/((R('.9')*n-8-2*((R('4.04')*n).log()+pi))/n).sqrt()<R('1.1')
    assert ((R(1)/6+3*R('.0004'))/(1-3*R('.0012')))<R('.17')
    assert 4*10**7*3*((1-R('1e-11'))**(-4)-1)<R('.005')
    g=250*56*R(56).sqrt()*200000*(R('5.025')/R(56).sqrt())**200
    assert g<R('5.37e-25')
    assert (R('1e-18')+g)*5/(1-R('1.04')/4)<R('7e-18')
    W=(R('5.5')/n.sqrt())**200
    assert R(4)**-496<W
    amp=(68*pi).exp()*xi**-10
    tail=amp*2**10*10**26*n**2*n.sqrt()*W/(1-R(2)**R('-87.5'))
    assert tail<R('2.88e-19')
    alias=amp*((-132*pi).exp()/(1-(-120*pi).exp())+(-171*pi).exp()/(1-(-190*pi).exp()))
    assert alias<R('8.46e-16')
    assert R('4e-211')>2600*R(2600).sqrt()*(2*10**4+130)*R('1e-220')
    assert amp*(10**12*R('4e-211')+10**6*2600*R(2600).sqrt()*R('1e-215'))<R('1e-32')
    print('PASS return estimates, projected dyadic tail',tail.str(9),'alias',alias.str(9))

def from_h(P,D):
    path=Path('proj115.json')
    assert hashlib.sha256(path.read_bytes()).hexdigest()=='f859ac9ccd6cdbd29367efb7d3e0252ec4cde2146cec5eebc719447be2676a2b'
    data=json.loads(path.read_text())
    assert len(data)==10 and all(len(row)==11 for row in data)
    # Only the small-degree gauge, independent of the degree-199 chart data file.
    xi=R(2)**-24
    params,_=initial(K+1,11,xi)
    ctx.prec=640
    ctx.cap=K+1
    h=S([0,1])
    em=1-(-h).exp()
    pi=R.pi()
    i=Z(0,1)
    A=2*pi**2
    err=R(0,'1e-11')
    s0=params[2]
    y0=params[5]
    def subst(values):
        assert len(values)==K+1
        z=S([])
        for x in values[::-1]:z=z*em+x
        assert z.prec>=K+1
        return z
    si=subst([s0[j]/xi**j for j in range(K+1)])
    y=subst([(y0[j]+R(0,'1e-95'))/xi**j for j in range(K+1)])
    c=[]
    for j in range(K+1):
        z=sum(Z(R(row[j][0]),R(row[j][1]))*(2*pi*i*l/10).exp() for l,row in enumerate(data))
        c.append(z*(68*pi).exp()/(10*xi**j)+Z(err,err))
    cm=subst(c)
    cp=subst([x.conjugate() for x in c])
    P=S([R(P[j]) for j in range(K+1)])
    D=S([R(D[j]) for j in range(K+1)])
    def at(a,C):
        g=P*(a*D).exp()*C
        return [sum(comb(j,u)*(g*D**u)[j-u].imag for u in range(j+1)) for j in range(K+1)]
    neg=at(-A,(A*si).exp()*cp*((pi*i*y).exp()+pi*i*cm)/2)
    pos=at(A,-cm*(-pi*i*y).exp()/2)
    published=[re.findall(r'\[[^]]+\]',s) for s in Path('multi115.log').read_text().splitlines() if s.startswith('J ')]
    assert len(published)==11
    base=[s.split() for s in Path('diag114-34.txt').read_text().splitlines() if s.startswith('amplitudes ')]
    for j,(u,v) in enumerate(zip(neg,pos)):
        assert u.overlaps(R(published[j][0])) and v.overlaps(R(published[j][1]))
        assert int(base[j][1])==j
    def num(n,j):
        return -(-1)**j*neg[j]-(-1)**n*pos[j]
    for n in [229,230]:
        for j in range(11):
            ref=-(-1)**j*R(base[j][2])-(-1)**n*R(base[j][3])
            z=num(n,j)
            assert z>0 and abs(z/ref-1)<R('1e-7')
            if j in [1,2]:
                lo,up=[None,(577,578),(206000,206100)][j]
                assert lo<z*A**j/(pi*R('4503063780.489','.004'))<up
            assert (229-j)*R('.202895118378028313')*num(n+1,j)>2*A*z
    print('PASS direct h moments agree with 22 printed amplitudes, both parity envelopes and growth')
    for n,l,u in [(229,'.77221','.77222'),(230,'1.78441','1.78442'),(231,'4.14226','4.14227')]:
        f=sum(A**j*num(n,j)*fac(n-2-j)/fac(n-2) for j in range(K+1))/pi
        g=A**(n-1)*R('.0485')/(fac(n-2)*R('.202895118378028313')**n*n*R(n).sqrt())
        assert R(l)<f/g<R(u)
        print('PASS',n,'ratio', (f/g).str(10))
if __name__=='__main__':
    P,D=kernels()
    constants()
    from_h(P,D)
