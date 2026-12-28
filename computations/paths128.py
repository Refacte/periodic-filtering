"""Coordinator for one finite set of fresh 21,000-site replays, no scheduler."""
from pathlib import Path as P
import os,subprocess as sp,sys,time,hashlib,json,shutil,datetime,csv
from concurrent.futures import ThreadPoolExecutor,as_completed
import flint
assert __debug__ and flint.__version__=='0.9.0' and flint.__FLINT_VERSION__=='3.6.0'
src=P(__file__).resolve().parent
assert len(sys.argv)==3 and 0<int(sys.argv[1])<=256
out=P(sys.argv[2]).resolve()
assert out!=src and src not in out.parents and not out.exists()
out.mkdir(exist_ok=True)
now=lambda:datetime.datetime.now(datetime.timezone.utc).isoformat()
sha=lambda x: hashlib.sha256(x).hexdigest()
for j in (0,53):
    f='pilot%dv127.txt'%j
    if not (out/f).exists():shutil.copyfile(src/f,out/f)
    assert (src/f).read_bytes()==(out/f).read_bytes()
def job(i):
    f=out/('pilot%dv127.txt'%i)
    assert not f.exists()
    t=time.monotonic()
    a=now()
    p=sp.run([sys.executable,'-B','-u','residual127.py',str(i)],cwd=src,capture_output=True,creationflags=getattr(sp,'BELOW_NORMAL_PRIORITY_CLASS',0))
    d=round(time.monotonic()-t,2)
    r=p.stdout.replace(b'\r\n',b'\n')
    ok=p.returncode==0 and r.strip().endswith(('PASS stricter final residual at node '+str(i)).encode()) and len(r.splitlines())==5
    if ok:
        with f.open('xb') as h:h.write(r)
    else:
        (out/('error%d-%s.txt'%(i,time.time_ns()))).write_bytes(p.stdout+b'\n'+p.stderr)
    return dict(i=i,start=a,end=now(),seconds=d,exit=p.returncode,ok=ok,digest=sha(r))
order=[107,108,214,1,52,160,161,106]+[i for i in range(1,215) if i not in [107,108,214,1,52,53,160,161,106]]
assert len(set(order))==len(order)==213
workers=int(sys.argv[1]); todo=[i for i in order if not (out/f'pilot{i}v127.txt').exists()]
with (out/'runs.jsonl').open('a',encoding='ascii') as rec,ThreadPoolExecutor(workers) as pool:
    jobs=[]
    for k,i in enumerate(todo):
        if 0<k<workers:time.sleep(2)
        jobs.append(pool.submit(job,i))
    for f in as_completed(jobs):
        data=f.result()
        print(json.dumps(data),file=rec,flush=True)
        print(data['end'],data['i'],data['ok'],data['seconds'],flush=True)
assert all((out/f'pilot{i}v127.txt').is_file() for i in range(215))
sp.run([sys.executable,'-B','pilotcheck127.py',str(out)],cwd=src,check=True)
print('FINAL',now(),flush=True)
