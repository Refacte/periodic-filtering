"""Interior grid criterion, a synthetic comparison and an aliasing attack.
Inputs to upper are balls containing point samples on the positively oriented
circle, the exact sampling radius or an enclosure, and an upper bound for
the derivative norm after deleting the first 225 modes. No physical samples
are generated here. All synthetic numbers are separate from the physical tests.
"""
from flint import arb as B, acb as Z, ctx
from pathlib import Path
from math import prod
if not __debug__: raise SystemExit("enable assertions")
def upper(samples,radius,derivative):
    n=len(samples)
    assert n>225 and 0<radius<=1 and derivative>=0
    high=Z.dft(samples)[225:]
    e=sum(abs(x).upper()**2 for x in high).upper().sqrt()/n
    alias=B(3)/2*radius**n*derivative/n
    head=e+alias+(1-radius)*derivative
    return e,(head**2+(derivative/n)**2).sqrt()
def synthetic():
    # Coefficients of the omitted 23 fitted terms, normalized by an exact
    # comparison number. The large low polynomial must be eliminated by the DFT.
    ctx.prec=496
    N,M=2048,8192
    r=1-B(2)**-15
    p=B.pi()
    b=B(4503063780)
    entries=[s.split() for s in Path('diag114-34.txt').read_text().splitlines() if s.startswith('amplitudes ')]
    assert len(entries)==34
    terms=[[],[]]
    for j in range(11,34):
        i,x,y=entries[j][1:]
        assert int(i)==j
        scale=(2*p*p)**j/(p*b*prod(range(228-j,228)))
        for parity in range(2):
            v=scale*(-(-1)**j*B(x)-(-1)**parity*B(y))
            assert v>0
            terms[parity].append(v)
    assert all(sum(row)<B('2.17') for row in terms)
    d=B('2.17')*225*(1+B(225)/15).sqrt()
    assert d<1954
    c=[B(0)]*N
    c[224]=10**80*r**224
    energy=B(0)
    for a in range(225,M+1):
        v=sum(terms[a%2]);energy+=v*v
        c[a%N]+=v*r**a
        for row in terms:
            for i in range(23):
                row[i]=row[i]*(a+1-(9+i))/(a+1)
    trunc=B('2.17')*M/8*(B(225)/M)**9
    tail=B('2.17')**2*M/17*(B(225)/M)**18
    assert B('7.3664')**2<energy<energy+tail<B('7.3665')**2
    noise=Z(B(0,trunc),B(0,trunc))
    s=[z*N+noise for z in Z.dft(c,inverse=True)]
    e,u=upper(s,r,B(1954))
    print('SYNTHETIC omitted terms, direct energy norm (7.3664,7.3665)')
    print('grid',N,'observed',e.str(9),'certified upper',u.str(9))
    assert B('7.3664')<u<9
    # 11 z^(224+N) and 11*r^N z^224 give exactly the same point samples.
    c=[B(0)]*N
    c[224]=11*r**(224+N)
    e,u=upper([z*N for z in Z.dft(c,inverse=True)],r,B(11*(224+N)))
    assert e<B('1e-100') and u>11
    print('PASS invisible mode, observed < 1e-100, corrected upper > 11')
    print('PASS no physical samples or physical energy bounds used')
if __name__=='__main__': synthetic()
