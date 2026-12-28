"""Reproducible enclosures for finite scalar shooting. No cached numbers used in proof runs."""
from flint import arb as B,acb as C,ctx
from nodes120 import raw,compose
from branch120 import solve,model,node
from pathlib import Path
import json,sys
if not __debug__:raise ValueError
def settings(j):
    return {224:(1101,1780,'.0033'),1792:(2001,2950,'.01265'),0:(1031,1620,'.00265')}[j]
def build(j):
    m=model()
    L,d,w=settings(j)
    ctx.dps=d+40
    z=node(j,3584,B('.00015'))
    a,b,h=solve(z,m,d)
    sig=(2*b-1)/h
    assert abs(sig)<2 and abs(a-B('.9575'))<B('.001')
    W=B(w)
    v=compose(z,b,h,raw(z,a,L),W)
    wid=sum(t.rad() for row in v for t in row)
    print('chart',j,L,w,'width',wid.str(5),flush=True)
    assert wid<B('1e-952')
    return [[z,a,sig,h],*v]
def encode(x):
    return [t.str(1005,more=True) for t in (x.real,x.imag)]
def decode(u):
    return C(B(u[0]),B(u[1]))
def unpack(j,table):
    ctx.dps=1010
    out=[[decode(v) for v in row] for row in table]
    if j in (0,1792):
        assert all(t.imag.contains(0) for row in out for t in row)
        out=[[t.real for t in row] for row in out]
    assert all(sum(t.rad() for t in row)<B('1e-950') for row in out)
    return out
def seed(j):
    v=build(j)
    enc=[[encode(t) for t in row] for row in v]
    assert all(decode(t).contains(x) for row,p in zip(enc,v) for t,x in zip(row,p))
    return enc
if __name__=='__main__':
    j=int(sys.argv[1])
    e=seed(j)
    unpack(j,e)
    if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(e))
