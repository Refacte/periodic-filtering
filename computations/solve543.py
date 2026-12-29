"""Degree 543 via a scalar grid. Run one command per calculation. This can be expensive.
  python -B solve543.py ../new-run 4401 4
  python -B read134.py ../new-run 4401
For a separate computation with the original degree, change BOTH occurrences to 6751.
No run is started by the regression suite. No scheduler, network or background jobs.
"""
from pathlib import Path as P
import sys,hashlib,subprocess,concurrent.futures as cf,json,time
from datetime import datetime,timezone
from docket134 import read,sha,unpack
assert __debug__
p=P(__file__).resolve().parent
now=lambda:datetime.now(timezone.utc).isoformat()
def worker(L):
    assert L in [4401,6751]
    a=p/'fourier134.py'
    assert sha(a)=='cdd033ef04a9a85b6fb10f4ac75f812e68b1822b2a245b23835a3140966ef656'
    src=a.read_text()
    assert src.count('2048')==1
    src=src.replace('2048','744')
    if L==4401:
        for x,y in [('6751','4401'),('11840','8600'),('8950','6570'),("B('.09')","B('.16')")]:
            assert x in src
            src=src.replace(x,y)
    ns={'__name__':'scalar543'}
    exec(compile(src,'scalar543.py','exec'),ns)
    assert (ns['L'],ns['N'])==(L,744)
    return ns
def go(g,L,i):
    t=now()
    f=g/('node-%d-%d.txt'%(i,time.time_ns()))
    with f.open('xb') as dest:
        c=subprocess.run([sys.executable,'-B','-u','solve543.py','--one',str(L),str(i)],cwd=p,stdout=dest,stderr=subprocess.STDOUT,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
    if c.returncode:raise ArithmeticError(f)
    unpack(i,744,L,f.read_text())
    return dict(i=i,file=f.name,start=t,end=now(),ok=True,exit=0,sha=sha(f))
def run(g,L,n):
    assert 1<=n<=373 and g!=p and p not in g.parents
    g.mkdir(exist_ok=True)
    lock=g.with_name(g.name+'.lock')
    record=g.with_name(g.name+'.inputs.json')
    pin=dict(N=744,L=L,required=373,sources={f:sha(p/f) for f in ['solve543.py','fourier134.py','docket134.py','branch120.py','station121.py','nodes120.py','fast122.py','prefix114.py','fold105.py']})
    if record.exists():assert json.loads(record.read_text())==pin
    with lock.open('x') as x:x.write(now())
    try:
        if not record.exists():record.write_text(json.dumps(pin,indent=2))
        d=g/'runs.jsonl'
        done=set()
        known=set()
        if d.exists():
            for row in map(json.loads,d.read_text().splitlines()):
                i=row['i']
                assert i not in done and row['ok'] is True and row['exit']==0 and 0<=i<=372
                f=g/row['file']
                assert f.resolve().parent==g and sha(f)==row['sha']
                unpack(i,744,L,f.read_text())
                known.add(f.name)
                done.add(i)
        assert {f.name for f in g.iterdir()}-{'runs.jsonl'}==known,'Inspect unregistered outputs first'
        order=[i*187%373 for i in range(373) if i*187%373 not in done]
        with cf.ThreadPoolExecutor(n) as pool,d.open('a') as out:
            tasks=[pool.submit(go,g,L,i) for i in order]
            try:
                for job in cf.as_completed(tasks):
                    row=job.result()
                    print(json.dumps(row),file=out,flush=True)
                    print(row['end'],row['i'],flush=True)
            except BaseException:
                for job in tasks:job.cancel()
                raise
        assert len(read(g,744,L))==373
        print("PASS 373 complete paths. Apply read134.py to this exact directory and degree.")
    finally:lock.unlink()
if __name__=='__main__':
    _,cmd,L,arg=sys.argv
    L=int(L)
    assert L in (4401,6751)
    if cmd=='--one':
        i=int(arg)
        assert 0<=i<=372
        ns=worker(L)
        ns['solve'](i,ns['chart'](i))
    else:run(P(cmd).resolve(),L,int(arg))
