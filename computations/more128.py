"""From a clean copy, pass a new output directory and optionally the worker count."""
from pathlib import Path
import concurrent.futures as cf,hashlib,sys,subprocess,time,json,datetime
if not __debug__:raise RuntimeError
indices=[103,116,127,132,92,126,110,101,95,113,129,105,107,128,121,123,82,88,102,106,99,119,114,86,93,131,111]
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def work(i):
    st=now()
    p=target/f'refine{i}.txt'
    with p.open("wb") as out:
        k=subprocess.run([sys.executable,'-B','-u','refine128.py',str(i)],cwd=Path(__file__).resolve().parent,stdout=out,stderr=subprocess.STDOUT)
    text=p.read_bytes()
    return dict(i=i,start=st,end=now(),exit=k.returncode,digest=hashlib.sha256(text).hexdigest(),ok=k.returncode==0 and text.decode().splitlines()[-1]==f'PASS refined node {i}')
if __name__=='__main__':
    target=Path(sys.argv[1]).resolve()
    target.mkdir()
    jobs=[]
    with cf.ThreadPoolExecutor(int(sys.argv[2]) if len(sys.argv)>2 else 4) as pool:
        for i in indices:
            jobs.append(pool.submit(work,i))
            time.sleep(.3)
        with (target/'runs.jsonl').open('w') as log:
            for j in cf.as_completed(jobs):
                result=j.result()
                print(json.dumps(result),file=log,flush=True)
                print(result['end'],result['i'],result['ok'],flush=True)
    assert all(j.result()['ok'] for j in jobs)
    print('PASS',len(jobs),'refinements')
