"""One local coordinator for the degree-2351 finite sweep. Requires a separate destination."""
from pathlib import Path as P
from datetime import datetime,timezone
import json,hashlib,sys,subprocess,concurrent.futures as cf,time
assert __debug__
now=lambda:datetime.now(timezone.utc).isoformat()
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
p=P(__file__).resolve().parent
def task(g,i):
 s=now()
 f=g/('node-%d-%d.txt'%(i,time.time_ns()))
 with f.open('xb') as file:
  z=subprocess.run([sys.executable,'-B','-u','middle134.py',str(i)],cwd=p,stdout=file,stderr=subprocess.STDOUT,creationflags=getattr(subprocess,'BELOW_NORMAL_PRIORITY_CLASS',0))
 ok=z.returncode==0 and f.read_text().strip().endswith('PASS complete stationary path %d 489 2351 21000'%i)
 return dict(i=i,file=f.name,start=s,end=now(),ok=ok,exit=z.returncode,sha=sha(f))
if __name__=='__main__':
 g=P(sys.argv[1]).resolve()
 assert g!=p and p not in g.parents
 g.mkdir(exist_ok=True)
 ledger=g/'runs.jsonl'
 old=set()
 for line in ledger.read_text().splitlines() if ledger.exists() else []:
  r=json.loads(line)
  if r['ok']:
   assert r['exit']==0 and r['i'] not in old and sha(g/r['file'])==r['sha']
   old.add(r['i'])
 todo=[(j*123)%245 for j in range(245) if (j*123)%245 not in old]
 assert set(todo)|old==set(range(245))
 n=int(sys.argv[2])
 with cf.ThreadPoolExecutor(n) as pool,ledger.open('a') as out:
  jobs=[]
  for i in todo:
   jobs.append(pool.submit(task,g,i))
   if len(jobs)<n:time.sleep(.5)
  for j in cf.as_completed(jobs):
   if j.cancelled():continue
   a=j.result()
   print(json.dumps(a),file=out,flush=True)
   print(a['end'],a['i'],a['ok'],flush=True)
   if a['ok']:old.add(a['i'])
   else:
    for v in jobs:v.cancel()
 assert len(old)==245
 print("PASS 245 validated paths")
