"""Put alongside propose.py and run with a fresh directory name."""
import sys
from pathlib import Path
import json
import propose
from cases import *

def generate(folder):
    original=propose.linprog
    states={}
    def observe(*args,**kwargs):
        result=original(*args,**kwargs)
        n=result.eqlin.marginals.size//2+1
        states['z']=result.x[:n].tolist()
        states['v']=result.x[n:2*n].tolist()
        return result
    propose.linprog=observe
    folder.mkdir(exist_ok=False)
    try:
        for name in CASES:
            a,rates,D=settings(name)
            if len(a)!=1: continue
            rows={}
            for B in budgets(a):
                k=B//8
                states.clear()
                q=propose.solve(a,D,rates,0,5*k,'seven',k)
                rows[str(B)]={**states,**q}
            (folder/(name+'.json')).write_text(json.dumps(rows,allow_nan=False,separators=(',',':'))+'\n',encoding='ascii')
    finally:
        propose.linprog=original
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B local_propose.py NEW_DIRECTORY')
    generate(Path(sys.argv[1]))

