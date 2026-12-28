"""Check signs of certified displacements and compare the earlier prescribed position."""
from pathlib import Path
from flint import ctx,arb as B,acb as C
from branch120 import node
from recover119 import get
from fractions import Fraction as Q
from station121 import at
if not __debug__:raise ValueError
def exact(s):
    a,b=s.strip()[1:-1].split(' +/- ')
    x,y=Q(a),Q(b)
    assert 0<y<Q('1e-838')
    return x,y
def main():
    y,*_=get()
    ctx.dps=1030
    assert B(32)*B('.024')*(B('.000151')+B('.024')**2)*B('2.2')/2<B('.001')
    assert B('1.22')+32*B('.000151')+B('.014')<B.pi()/2
    assert B(32)/(2450-32)<B('.014')
    assert B('1.23')>B('1.22')+32*B('.000151')
    assert B('.95')**2>B('.5')
    dj=9*B('4.68e10')*(4+2*(21000-2450))*B('1e-875')
    assert dj>B('1e-862') and dj>B(3000)*B('1e-877')
    assert 3*B('1.5e10')*dj<B('1e-848')
    print('PASS branch guard, normalized error and stationary enclosure')
    lines=Path('station121.log').read_text().splitlines()
    old=[B(v[9:]) for v in Path('shoot120.log').read_text().splitlines() if v.startswith('endpoint ')]
    assert len(old)==2
    data={}
    for v in lines:
        if v.startswith('PASS node'):
            j=int(v.split()[2])
            assert j not in data
            data[j]={}
        if v.startswith('endpoint '):
            tag,name,key,s=v.split(' ',3)
            assert (name,key) not in data[j]
            exact(s)
            data[j][name,key]=B(s)
    assert sorted(data)==[0,224,1792]
    for j,row in data.items():
        assert len(row)==(8 if j==224 else 4)
        def read(k):return C(row[k,'real'],row[k,'imag'] if j==224 else 0)
        pos,center,A,T=[read(k) for k in ['Y','T0','A2450','T2450']]
        assert abs(center-B('.88'))<B('.002')
        delta=(pos-at(y,node(j,3584,B('.00015'))))*B(10)**80
        assert B('4.4271')<delta.real<B('4.4274')
        if j==224:assert B('.0000440')<delta.imag<B('.0000441')
        else:assert delta.imag.is_zero()
        print('PASS index',j,'10^80 displacement',delta.str(14))
        if j==0:
            for value,p in zip([A.real,T.real],old):
                print('stationary minus trial', (value-p).str(12))
                assert B('1e-88')<abs(value-p)<B('1e-82')
    # Uniform slack and disk countermodels with the same four samples.
    o=B('1.2e-63')
    d=B('1.002e-60')
    assert (77000000+B('4.008'))*o+88008*d<B('1.81e-55')
    assert (B('.00015')*4096)**4>B('.14')
    assert (B('4e536')+1001)/B('3e671')<B('2e-135')
    assert B('2e-135')/B('.14')<B('2e-134') and (B('2e-135')+B('2e-134'))/B('.14')<B('2e-133')
    print('PASS two-slot countermodels in the disk class')
if __name__=='__main__':main()
