"""Two readouts from an entire verified grid. With no arguments, run only the tests."""
from flint import ctx,arb as B,acb as C
from pathlib import Path
import sys,math
from grid121 import N,mesh
if not __debug__:raise ValueError
def parse(text,i):
    # This is a transport format. Verify every input by a separate grid121.py replay.
    lines=text.strip().splitlines()
    mark=f'PASS coupled grid 429 node {i} at 6381510e-12'
    assert len(lines)>=3 and lines[-3]==mark and lines.count(mark)==1
    def value(k,name):
        tag=f'sample {i} {name} '
        assert lines[k].startswith(tag)
        u=B(lines[k][len(tag):])
        assert u.rad()<B('1e-1104') and u.is_finite()
        return u
    q=C(value(-2,'real'),value(-1,'imag'))
    assert abs(q)<B('2.1e-55')
    if i==0:assert q.imag.contains(0)
    return q
def extract(data):
    assert set(data)==set(range(215))
    a=B('6381510e-12')*4096
    tail=B('2e-55')*a**N/(1-a**N)
    for k in (228,229):
        v=data[0].real
        for i in range(1,215):
            phase=C(-B(2)*i*k/N).exp_pi_i()
            v+=2*(data[i]*phase).real
        val=v/(N*a**k)+B(0,tail)
        assert val.rad()*B('1.2e674')<B('9e-60')
        yield k,val
def wt(k):
    return (2*B.pi()**2*4096)**k/math.factorial(k-1)*(k-1)*(k-2)/(227*226)/B('4503063780.4878928094','1e-8')
def physical(folder):
    from recover119 import get
    import gauge116
    # Validate the independent analytic term before importing the proposal.
    vals=gauge116.verify(*gauge116.gauge())
    y,*_=get()
    ctx.dps=1260
    data={i:parse((folder/f'node-{i}.log').read_text(encoding='utf-8-sig'),i) for i in range(215)}
    for k,w in extract(data):
        q=vals[k-228][1]
        assert vals[k-228][0]==k-3
        trial=sum(y[l]/(k+1-l) for l in range(63))/(2*4096**k)
        # Orientation (-1)^n B_n. Add the gauge after cancelling in the unscaled slots.
        x=q+(-1)**k*wt(k)*(trial+w)+B(0,'1e-60')
        print('conditional scaled sign test at order',k+1,x.str(23),'positive' if x>0 else 'negative' if x<0 else 'undetermined')
def test():
    ctx.dps=1260
    a=B('6381510e-12')*4096
    assert 0<a<1 and N==429
    C0=3*B('4.68e10')*(4+2*(21000-2450))
    dJ=3*C0*B('1e-1129')
    assert dJ>B('1e-1120') and dJ>B(3000)*B('1e-1130')
    assert 88008*dJ+77000000*3000*B('1e-1130')+B('4.008e-1120')<B('1e-1107')
    u=(21000+32)*B('6381510e-12')/(1-B('6381510e-12'))/4
    c=(u/u.tan()).sqrt()
    assert (2-c+u/c)/B(21000-32).sqrt()<B('.00724')
    fixture={}
    for i in range(215):
        z=4096*mesh(i)
        f=B('3e-80')+B('1e-78')*z**5+B('2e-672')*z**228-B('4e-674')*z**229+B('9e-56')*z**657
        fixture[i]=f+C(B(0,'1e-1105'),B(0,'1e-1105'))
    vals=list(extract(fixture))
    for (k,v),target in zip(vals,['2e-672','-4e-674']):
        assert v.contains(B(target))
        print('PASS synthetic coefficient',k,'scaled radius', (B('1.2e674')*v.rad()).str(8))
    bad=dict(fixture);del bad[214]
    try:list(extract(bad))
    except AssertionError:pass
    else:raise ValueError('incomplete grid accepted')
    print('PASS missing node refused, near-diagonal alias charged, separate sign test')
    if Path('grid121.log').is_file():
        text=Path('grid121.log').read_text(encoding='utf-8-sig')
        y=parse(text,0)
        assert y.real>0
        print('PASS actual grid sample 0',y.real.str(13))
        try:parse(text,1)
        except AssertionError:pass
        else:raise ValueError('wrong index accepted')
if __name__=='__main__':
    if len(sys.argv)>1:physical(Path(sys.argv[1]))
    else:test()
