"""Regenerate the degree-62 centers for the transpose. Called from edition root."""
from pathlib import Path
import hashlib,json,sys
import chain117 as m
from flint import arb as B,arb_series as S,ctx
if not __debug__:raise RuntimeError
def generate():
    assert hashlib.sha256(Path('trial108/coeff108-1150.txt').read_bytes()).hexdigest()=='8b6a072e150d57b6fc4abe7485ddfd1572e41c50e430650080dd0d1fcb5aa191'
    assert hashlib.sha256(Path('chain117.py').read_bytes()).hexdigest()=='9a7e9f10be2262e0f20f20982d6f2f15496bbaeb89af2f29fdbb16b5375b4d6f'
    buf=[]
    def pack(x):
        assert x.prec>=63
        return [x[j].mid().str(80) for j in range(63)]
    def save(i,t,dt,u):
        if not len(buf):assert i==2450
        elif i!=0:assert i==2450-len(buf)
        buf.append([i,*[pack(z) for z in (*t,*dt,*u)]])
    path=Path("chain117.py")
    code=path.read_text()
    def insert(old,new):
        nonlocal code
        assert code.count(old)==1
        code=code.replace(old,new)
    insert('    x=mmid(x);dx=mmid(dx)\n    for i','    x=mmid(x);dx=mmid(dx)\n    if not proposal:save(N,x,dx,())\n    for i')
    insert('        require(mnorm(U)<1000)','        require(mnorm(U)<1000)\n        save(i,t,dt,U)')
    insert('    C0=mm(inv(M),mm(H,P))','    C0=mm(inv(M),mm(H,P))\n    save(0,(y,T),(),C0+inv(M))')
    ns=vars(m).copy()
    ns["save"]=save
    exec(code,ns)
    raw=Path("chain117.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8'
    ns['run'](raw.decode('ascii'))
    assert len(buf)==2451
    return buf
if __name__=='__main__':
    import gzip
    raw=json.dumps(generate(),separators=(',',':')).encode()
    print('records',len(raw),hashlib.sha256(raw).hexdigest())
    Path(sys.argv[1]).write_bytes(gzip.compress(raw,compresslevel=2,mtime=0))
