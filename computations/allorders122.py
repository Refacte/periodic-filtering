"""Independent Fourier extraction and direct Lagrange inversion, orders 4 through 246.
Use complete local logs from the finite-path proof. No synthetic data enter this test.
"""
from pathlib import Path
import sys,math
import recoverycheck122 as main
from recoverycheck122 import B,C,ctx,sample
import gauge116 as gauge
from reconstruct121 import extract
from recover119 import get
if not __debug__:raise RuntimeError("enable assertions")
def analytic():
    R,Q=gauge.gauge()
    poly=Q.p.coeffs()
    assert all(not j%2 or a==0 for j,a in enumerate(poly))
    assert Q.e<B('2e-23')
    scale=gauge.s.scale
    # Drop the Taylor polynomial tail only after adding the certified Wiener error.
    ctx.dps=1260
    row=[x/scale**(2*j) for j,x in enumerate(poly[::2])]
    assert len(row)>247
    values={}
    for n in range(4,248):
        total=sum(row[j]*j*math.comb(2*n-j-1,n-j)*2**j for j in range(1,n+1))/(n*4**n)
        values[n]=(total+B(0,Q.e))/R**n
    return values
def read(folder):
    ctx.dps=1260
    assert {f.name for f in folder.glob("node-*.log")}=={f"node-{j}.log" for j in range(215)}
    d={j:sample((folder/f"node-{j}.log").read_text(encoding="ascii"),j) for j in range(215)}
    for i,f in [(0,'grid121.log'),(107,'imag121.log')]:
        u=sample(Path(f).read_text(encoding='utf-8-sig'),i)
        assert u.overlaps(d[i])
        assert d[i].real.contains(u.real.mid()) and d[i].imag.contains(u.imag.mid())
    print('PASS 215 stored representatives. Both prior nodes overlap.')
    return d
def check(folder):
    y,*_=get()
    vals=analytic()
    data=read(folder)
    short=dict(extract(data))
    aa=main.radius()
    row=[C(data[0].real)]+[data[i] for i in range(1,215)]+[data[i].conjugate() for i in range(214,0,-1)]
    assert len(row)==429
    # A transform of the centers avoids the blowup of rectangles under FFT.
    # Propagate the independent radii by a triangle bound once in each mode.
    dft=C.dft([x.mid() for x in row])
    error=sum(x.rad().upper() for x in row)/429
    assert error<B('1.45e-1106')
    compare=dict(main.extract(data))
    prior={int(v.split()[1]):B(v.split(' ',2)[2]) for v in Path('prefix114.log').read_text().splitlines() if v.startswith('B ')}
    results={}
    for k in range(3,247):
        n=k+1
        assert dft[k].imag.contains(0)
        coeff=(dft[k].real/429+B(0,error))/aa**k+B(0,main.tail())
        if k in short:assert short[k].overlaps(coeff)
        if k in compare:assert compare[k].overlaps(coeff)
        trial=(sum(y[l]/(k+1-l) for l in range(min(63,n))))/(2*4096**k)
        mult=main.weight(k)
        x=mult*((-1)**k*(trial+coeff)+vals[n]/4096**k)+B(0,main.cutoff(k))
        assert x.is_finite()
        if n<=25:
            assert ((-1)**n*x*4096**k/mult).overlaps(prior[n])
        results[n]=x
        print(n,x.str(19),'+' if x>0 else '-' if x<0 else '?')
    print('PASS all 22 lower-order overlap checks and both previous slot readers')
    return results
if __name__=='__main__':check(Path(sys.argv[1]) if len(sys.argv)>1 else Path('circle122'))
