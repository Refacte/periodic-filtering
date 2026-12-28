"""Additional re-elaboration and replay of project modules by the Lean kernel.
Run with LEAN_PATH set as for parallel85.py --cached. Independent of transcript suite.
Selects explicit target modules. Does not replay imported libraries from an empty environment.
"""
from pathlib import Path as P
import concurrent.futures as cf,subprocess as sp,sys,os,re,time,hashlib,tempfile
if not __debug__:raise ValueError
if "LEAN_PATH" in os.environ:
    os.environ["LEAN_PATH"] = os.pathsep.join(os.path.abspath(v) for v in os.environ["LEAN_PATH"].split(os.pathsep) if v)
src=P(__file__).resolve().parent
pin=(src/'lean-toolchain').read_text().strip()
lean=['elan','run',pin,'lean']
bindir=P(sp.check_output(lean+['--print-prefix'],text=True).strip())/'bin'
checker=bindir.parent/'src'/'lean'/'LeanChecker.lean'
assert checker.is_file() and os.environ.get('LEAN_PATH')
modules=(src/'check.py').read_text().split('modules = "')[1].split('"')[0].split()
report=(src/'Checks.log').read_text(encoding='utf8')
assert len(modules)==248 and 'PASS 248 modules, 1672 public declaration checks' in report
cache=tempfile.TemporaryDirectory()
tmp=P(cache.name)
env={**os.environ,'LEAN_PATH':str(tmp)+os.pathsep+os.environ['LEAN_PATH'],'LEAN_NUM_THREADS':'1'}
srcs={}
for s in modules:
    f=s+'.lean'
    v=(src/f).read_bytes()
    digest=hashlib.sha256(v).hexdigest()
    assert 'PASS '+f+' '+digest in report
    srcs[s]=v.decode('utf8')
    if (tmp/f).exists():assert (tmp/f).read_bytes()==v
    else:(tmp/f).write_bytes(v)
# Use the installed checker's verbatim replayFromImports. Avoid re-enumerating
# every Mathlib olean under LEAN_PATH for every target during module selection.
code=checker.read_text(encoding='utf8')
body=code[:code.index('unsafe def replayFromFresh')]
assert 'env.replay newConstants' in body and 'unsafe def replayFromImports' in body
(tmp/'Driver129.lean').write_bytes((body+'''
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for s in args do
    replayFromImports s.toName
    IO.println ("replaying " ++ s)
''').encode())
def build(s):
    f=s+'.lean'
    out=s+'.olean'
    r=sp.run(lean+['-j','1','-DwarningAsError=true','-o',out,f],cwd=tmp,env=env,capture_output=True)
    if r.returncode:raise RuntimeError((s,(r.stdout+r.stderr)[-1000:]))
    body=r.stdout.decode().strip().splitlines()
    assert len(body)>0 and all(x in report for x in body),s
    (tmp/(s+'.compile')).write_bytes(r.stdout)
def replay(group):
    r=sp.run(lean+['-j','1','--run','Driver129.lean',*group],cwd=tmp,env=env,capture_output=True)
    if r.returncode:raise RuntimeError((group,(r.stdout+r.stderr)[-1000:]))
    rows=r.stdout.decode().strip().splitlines()
    assert sorted(rows)==sorted('replaying '+s for s in group),(group,rows)
    for s in group: print('PASS replay',s,flush=True)
def main():
    order=modules[241:]+modules[232:241]+modules[:232]
    deps={s:set(re.findall(r'^import (\S+)',srcs[s],re.M)) & set(modules) for s in order}
    with cf.ThreadPoolExecutor(4) as pool, cf.ThreadPoolExecutor(2) as check:
        tasks={};pending=[];r=[]
        for s in order:
            def job(s=s):
                for t in deps[s]:tasks[t].result()
                build(s)
            assert deps[s]<=tasks.keys(),(s,deps[s])
            tasks[s]=pool.submit(job)
        for f in cf.as_completed(tasks.values()):
            f.result()
            pending.append(next(s for s in order if tasks[s]==f))
            if len(pending)==6:
                r.append(check.submit(replay,pending))
                pending=[]
            for y in r:
                if y.done():y.result()
        if pending:r.append(check.submit(replay,pending))
        for y in r:y.result()
    print('PASS replay of',len(modules),'explicit modules, imports trusted')
if __name__=='__main__':main()
