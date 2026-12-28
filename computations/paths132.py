"""Recompute all 215 representatives on the new common grid. Reuse the ordering of edition 129.
A new directory is recommended. Existing successful attempts are checked before restart.
One writer only. Run with Python assertions on, from the edition directory.
"""
from pathlib import Path as P
import subprocess as sp,sys,concurrent.futures as cf,datetime,time,hashlib,json
from more128 import indices
import flint
assert __debug__ and flint.__version__=='0.9.0' and flint.__FLINT_VERSION__=='3.6.0'
src=P(__file__).resolve().parent
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
sha=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
def job(i):
    p=out/('trial-%d-%d.txt'%(i,time.time_ns()))
    t=now()
    with p.open('xb') as f:
        c=sp.run([sys.executable,'-B','-u','refine132.py',str(i)],cwd=src,stdout=f,stderr=sp.STDOUT,creationflags=getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0))
    lines=p.read_text(errors='replace').splitlines()
    ok=c.returncode==0 and len(lines)==6 and lines[-1]==f'PASS validated node {i}'
    return dict(i=i,required=i not in indices,file=p.name,start=t,end=now(),exit=c.returncode,ok=ok,sha=sha(p))
if __name__=='__main__':
    out=P(sys.argv[1]).resolve()
    assert out!=src and src not in out.parents
    out.mkdir(exist_ok=True)
    path=out/'runs.jsonl'
    done=set()
    for r in ([] if not path.exists() else map(json.loads,path.read_text().splitlines())):
        if r['ok']:
            assert r['exit']==0 and sha(out/r['file'])==r['sha'] and r['i'] not in done
            done.add(r['i'])
    first=[0,161,214,40,120,133,140,80,158,17]
    todo=first+[i for i in range(215) if i not in first+indices]+indices
    assert sorted(todo)==list(range(215)) and len(indices)==27
    with path.open('a',encoding='ascii') as log,cf.ThreadPoolExecutor(int(sys.argv[2])) as pool:
        jobs=[]
        for i in todo:
            if i in done:continue
            jobs.append(pool.submit(job,i))
            if len(jobs)<int(sys.argv[2]):time.sleep(.55)
        for j in cf.as_completed(jobs):
            r=j.result()
            print(json.dumps(r),file=log,flush=True)
            print(r['end'],r['i'],r['ok'],flush=True)
            if r['ok']:done.add(r['i'])
    assert done==set(range(215)),set(range(215))-done
    print('PASS 215 homogeneous validations')
