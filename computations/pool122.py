"""Run a specified finite list locally. Close the executor after all results or errors.
Output directory must exist. Request separate runs only for disjoint index sets.
"""
import sys,os,time,ctypes,contextlib
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from batch122 import chartlib,run,ctx,parse
models=None
def worker(job):
    global models
    folder,i=job
    out=folder/f'node-{i}.log'
    if out.exists():raise FileExistsError(out)
    if os.name=='nt':
        k=ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(),0x4000)
    if models is None:models=chartlib.model()
    t=time.monotonic()
    with (folder/f'timing-{i}.txt').open('x',encoding='ascii') as h,contextlib.redirect_stdout(h):
        result=run(i,models,True)
    ctx.dps=1260
    parse(result,i)
    with out.open('x',encoding='ascii',newline='\n') as h:h.write(result)
    return i,round(time.monotonic()-t,2)
if __name__=='__main__':
    folder=Path(sys.argv[1])
    workers=int(sys.argv[2])
    indices=list(map(int,sys.argv[3:]))
    assert indices and len(set(indices))==len(indices) and folder.is_dir()
    assert all(0<=i<=214 for i in indices)
    assert all(not (folder/f'node-{i}.log').exists() for i in indices)
    with ProcessPoolExecutor(max_workers=workers) as pool:
        tasks=[pool.submit(worker,(folder,i)) for i in indices]
        for f in tasks:print('verified',f.result(),flush=True)
