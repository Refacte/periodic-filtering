from pathlib import Path
import subprocess,sys,concurrent.futures as cf,os
def run(f):
 if f=='chain117':
  from transpose118 import inp
  inp('trial108/coeff108-1150.txt','8b6a072e150d57b6fc4abe7485ddfd1572e41c50e430650080dd0d1fcb5aa191')
  inp('chain117.json','6fc158fc6f16e10ebe87f60e5ecdf62518b004e9b4812836b305dbb78989b1e8')
 bare=(f.endswith(('93','94','95','96')) and f not in ('quartic93','prices94','rotations96')) or f.endswith(('85','86','87','88','89','90')) or f in ('tie91','moments92','mutate92','verify84','lift84','compare84','join84','caps84','contact83','sharp82','witness81')
 cmd=[sys.executable,'-B']+(['-S'] if bare else [])+(['verify85.py',f[:-2]] if f in ('original85','cross85') else [f+'.py'])
 p=subprocess.run(cmd,capture_output=True,text=True,encoding='utf-8',env={**os.environ,'PYTHONUTF8':'1','OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
 out=p.stdout.strip().splitlines()
 exp=Path(f+'.log').read_text(encoding='utf-8-sig').strip().splitlines()
 if out!=exp or p.returncode:
  print(f,p.stderr[-600:],next(((a[:120],b[:120]) for a,b in zip(out,exp) if a!=b),[len(out),len(exp)]),flush=True)
  return "FAIL "+f
 return f"PASS {f} {len(out)} lines"
if __name__=='__main__':
 os.chdir(Path(__file__).resolve().parent)
 if not __debug__:raise RuntimeError('Enable assertions')
 suite=Path('Suite132.log').read_text().splitlines()
 names=[a.split()[1] for a in suite]
 if len(sys.argv)>1:
  ns=sys.argv[1:]
  assert set(ns)<=set(names)
  suite=[s for s in suite if s.split()[1] in ns]
  names=[s.split()[1] for s in suite]
 with cf.ThreadPoolExecutor(4) as executor:
  lines=list(executor.map(run,names))
 assert lines==suite,[s for s in lines if s.startswith('FAIL')]
 print('PASS',len(lines),'computational transcript matches')
