'''Optional local rebuild. Run python -B parallel85.py --cached as for check.py.
The early files importing Rolle71, Margins71, Envelope71 stay in one group.
Uses seven temporary copies with separate output trees.'''
import re, sys, shutil, tempfile, subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import check
root=Path(__file__).resolve().parent
names=check.modules
assert sys.argv[1:] in ([],['--cached'])
assert {p.stem for p in root.glob('*.lean')}==set(names) and len(set(names))==len(names)
def run(group):
 with tempfile.TemporaryDirectory() as tmp:
    dst=Path(tmp)
    for m in group:shutil.copyfile(root/(m+'.lean'),dst/(m+'.lean'))
    shutil.copyfile(root/'lean-toolchain',dst/'lean-toolchain')
    code=(root/'check.py').read_text(encoding='utf8')
    old='modules = "'+' '.join(names)+'".split()'
    assert code.count(old)==1
    (dst/'check.py').write_text(code.replace(old,'modules = '+repr(group)),encoding='utf8')
    result=subprocess.run([sys.executable,'-B','check.py']+sys.argv[1:],cwd=dst,text=True,
       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
    if result.returncode:raise RuntimeError(result.stdout)
    h=result.stdout.strip().splitlines()
    n=int(re.fullmatch('PASS '+str(len(group))+r' modules, (\d+) public declaration checks',h[-1])[1])
    return h[0],h[1:-1],n
if __name__=='__main__':
 groups=[names[i:i+8] for i in range(0,len(names),8)]
 with ThreadPoolExecutor(max_workers=6) as pool:rows=list(pool.map(run,groups))
 assert len({r[0] for r in rows})==1
 print(rows[0][0])
 for _,lines,_ in rows:print('\n'.join(lines))
 print('PASS',len(names),'modules,',sum(r[2] for r in rows),'public declaration checks')
