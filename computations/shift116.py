"""Independent cross-check of the finite test in Theorem 144.
Usage: python -B shift116.py path-to-edition [path-to-chart]
With no cached chart it constructs the input from scratch. Four workers.
The full chart, constant branch routine and FLINT arithmetic are shared.
This diagnostic does not provide an independent analytic proof.
"""
import os,sys,json,hashlib,concurrent.futures as cf
from pathlib import Path
from itertools import repeat
if not __debug__:
    raise SystemExit("enable assertions")
root=Path(sys.argv[1]).resolve()
cache=Path(sys.argv[2]).resolve() if len(sys.argv)>2 else None
sys.path.insert(0,str(root))
os.chdir(root)
import multi115 as old
from flint import acb as Z,arb as R,acb_series as S,ctx

def testeq(u,h,si):
    assert ctx.cap==11 and h[0].is_zero()
    z=-h*u
    p=S([1])
    a=p
    for j in range(1,11):
        p=p*z
        a=a+p/(j+1)
    # Both terminal constants are in the open lower half plane.
    return u*a+si*((1+h*u)/u).log()

def testcalc(w,T,a,c,i):
    y=(a*T).exp()
    z=(a*w).exp()
    ch=(z+1/z)/2
    sh=(z-1/z)/2
    v=c+i-T
    g=y*ch
    b=y*sh/w
    f=g+v*b
    fw=y*(a*sh+(v/w)*(a*ch-sh/w))
    ft=a*f-b
    return f,fw,ft,g,b

def alt():
    src=Path('multi115.py').read_text()
    for x,y in [
        ('ctx.prec=950','ctx.prec=1060'),
        ('2*R(j)/P,-H','R(2*j+1)/P,-H'),
        ('2*pi*i*j/P','pi*i*(2*j+1)/P'),
        ('G=(2-c)*A+(1+A)*T','G=(2-c)*(1+A)+(1+A)*T-(2-c)'),
        ('size((2+c)*A-(1+A)*T+G)','size((2+c-T)*(1+A)-(2+c)+G)'),
        ('max_workers=P','max_workers=4')]:
        assert src.count(x)==1
        src=src.replace(x,y)
    ns={'__name__':'shifted_worker'}
    exec(compile(src,'shifted_worker','exec'),ns)
    ns['logeq']=testeq
    ns['calc']=testcalc
    return ns
def run(raw,j):
    return alt()['observation'](raw,j)

if __name__=='__main__':
    raw=cache.read_text() if cache else old.generate()
    print('chart',hashlib.sha256(raw.encode()).hexdigest(),flush=True)
    ns=alt()
    ns['charttests'](raw,True)
    with cf.ProcessPoolExecutor(max_workers=4) as pool:
        vals=[]
        for i,v in enumerate(pool.map(run,repeat(raw),range(10))):
            vals.append(v)
            print('PASS shifted',2*i+1,'/10',flush=True)
    ns['combine'](raw,vals)
