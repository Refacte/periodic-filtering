"""Finite, resumable sample generation. Writes only new files in the chosen directory.
Use separate index spans for concurrent processes. The reader checks completeness.
"""
from fast122 import run,chartlib,ctx
from reconstruct121 import parse
from pathlib import Path
import time,sys
if not __debug__:raise ValueError
def generate(folder,indices):
    assert folder.is_dir() and all(0<=i<=214 for i in indices)
    models=chartlib.model()
    for i in indices:
        out=folder/f'node-{i}.log'
        if out.exists():raise FileExistsError(out)
        t=time.monotonic()
        text=run(i,models,True)
        ctx.dps=1260
        parse(text,i)
        with out.open('x',encoding='ascii',newline='\n') as h:h.write(text)
        print('stored',i,time.monotonic()-t,flush=True)
if __name__=='__main__':generate(Path(sys.argv[1]),list(map(int,sys.argv[2:])))
