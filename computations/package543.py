"""One coordinator for a resumable order-543, degree-4001 scalar certificate.
Run from package root. See Solver134.md. Requires a fresh external target directory
or an existing matching run with no live writer. The regression suite never starts a sweep.
"""
from pathlib import Path as P
from datetime import datetime,timezone,timedelta
from concurrent.futures import ThreadPoolExecutor,as_completed
import subprocess as sp,json,sys,re
from docket134 import sha,upper,F,need,stats
assert __debug__
root=P(__file__).resolve().parent
now=lambda:datetime.now(timezone.utc).isoformat()
def inputs():
    pins={p:sha(root/p) for p in ('package543.py','docket134.py','fast543.py','triangle122.py','nodes120.py',
        'station121.py','chart121.py','transpose118.py','jets118.gz','accelerate122.py','chain117.py','prefix114.py','fast122.py','fold105.py','branch120.py','signs104.py','grid121.py')}
    need(pins['fast543.py']=='1630efca7b0f66ec7beb1871416d279786fa1098dd025b5f00fb560c2747d3b7')
    return dict(N=744,L=4001,M=21000,required=373,sources=pins)
def position(f,i):
    raw=f.read_text('ascii').splitlines()
    need(len(raw)==9 and raw[0]==f'inputs {i} 744 4001 21000 7605')
    need(raw[-1]==f'PASS complete stationary path {i} 744 4001 21000')
    need(raw[1]==f'raw {i} 4001 4001' and raw[3].startswith('proposal 144 fold '))
    upper(raw[2],f'composed {i}',2350)
    name,j,m,a,n,b=raw[4].split()
    need(name=='position' and int(j)==i and -9000<=int(a)<=0 and -9000<=int(b)<=0)
    x,y=int(m)*F(2)**int(a),int(n)*F(2)**int(b)
    need(x*x+y*y<4 and (y==0)==(i in (0,372)))
    T,R,G=(upper(t,n,2320) for t,n in zip(raw[5:8],('terminal','ordinary','fold'),strict=True))
    return x,y,23900000000*R+11500000*T+4*G
def audit(g,pilots=False):
    if not pilots:need(json.loads((g/'inputs.json').read_text())==inputs())
    ledger=g/'runs.jsonl'
    indexed={'runs.jsonl'} if pilots else {'inputs.json','runs.jsonl'}
    data={}
    for line in ledger.read_text().splitlines():
        d=json.loads(line)
        i=d['i']
        need(type(i)==int and i in range(373) and i not in data)
        need(d['ok'] is True and type(d['exit'])==int and d['exit']==0 and d['file']==f'path{i}.txt')
        t,u=map(datetime.fromisoformat,[d['start'],d['end']])
        need(t<u and t.utcoffset()==u.utcoffset()==timedelta())
        f=g/d['file']
        need(sha(f)==d['sha'])
        data[i]=position(f,i)
        indexed.add(f.name)
    need(indexed=={f.name for f in g.iterdir()})
    if pilots:need(set(data)=={0,186,372})
    return dict(sorted(data.items()))
def validated(g):
    data=audit(g)
    need(set(data)==set(range(373)) and len(set(t[:2] for t in data.values()))==373)
    stats(data,744)
    return data
def job(g,i):
    t=now()
    f=g/f'path{i}.txt'
    with f.open('xb') as h:
        z=sp.run([sys.executable,'-B','-u','fast543.py',str(i)],cwd=root,stdout=h,stderr=sp.STDOUT,
                 creationflags=getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0))
    if z.returncode:raise ValueError('See '+f.name)
    position(f,i)
    return dict(i=i,file=f.name,start=t,end=now(),exit=z.returncode,ok=True,sha=sha(f))
def run(g,threads,limit):
    assert 1<=threads<=373 and 0<=limit<=373 and root not in g.parents and g!=root
    g.mkdir(exist_ok=True)
    lock=g.with_name(g.name+'.lock')
    with lock.open('x') as h:h.write(now())
    try:
        if not any(g.iterdir()):
            pilots=root/'fast134'
            audit(pilots,True)
            for f in pilots.iterdir():(g/f.name).write_bytes(f.read_bytes())
            (g/'inputs.json').write_text(json.dumps(inputs(),indent=2))
        old=audit(g)
        plan=list(dict.fromkeys([1,371,93,279]+[j*187%373 for j in range(373)]))
        need(set(plan)==set(range(373)))
        todo=[i for i in plan if i not in old][:limit]
        with (g/'runs.jsonl').open('a') as log,ThreadPoolExecutor(threads) as pool:
            tasks=[pool.submit(job,g,i) for i in todo]
            error=None
            for j in as_completed(tasks):
                if j.cancelled():continue
                try:r=j.result()
                except Exception as e:
                    error=e
                    for v in tasks:v.cancel()
                    continue
                print(json.dumps(r),file=log,flush=True)
                print(r['end'],r['i'],flush=True)
            if error:raise error
        count=len(audit(g))
        print('stored',count,'out of 373')
        if count==373:validated(g);print('Ready for read134.py on this exact folder and degree 4001')
        else:print('Partial. No Fourier result.')
    finally:lock.unlink()
if __name__=='__main__':
    run(P(sys.argv[1]).resolve(),int(sys.argv[2]),int(sys.argv[3]) if len(sys.argv)>3 else 373)
