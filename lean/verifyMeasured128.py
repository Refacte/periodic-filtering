"""Compile the stand-alone Lean checker and replay its declarations, trusting Lean's imports."""
from pathlib import Path as P
import os,tempfile,subprocess as sp,hashlib,sys
if "LEAN_PATH" in os.environ:
    os.environ["LEAN_PATH"] = os.pathsep.join(os.path.abspath(v) for v in os.environ["LEAN_PATH"].split(os.pathsep) if v)
if not __debug__:raise ValueError
import contextlib
data=P(__file__).resolve().parent.parent/"computations"
sys.path.insert(0,str(data))
raw=P('arithmetic128/Measured128.lean').read_bytes()
with contextlib.chdir(data):
    import witness128
    regenerated=witness128.source().encode()
assert raw==regenerated
lean=['elan','run',P('lean-toolchain').read_text().strip(),'lean']
prefix=P(sp.check_output(lean+['--print-prefix'],text=True).strip())
lib=(prefix/'src/lean/LeanChecker.lean').read_text(encoding='utf8')
head=lib[:lib.index('unsafe def replayFromFresh')]
assert 'env.replay newConstants' in head
with tempfile.TemporaryDirectory() as d:
    dst=P(d)
    (dst/'Measured128.lean').write_bytes(raw)
    (dst/'Driver.lean').write_bytes((head+'''
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  replayFromImports `Measured128
  IO.println "replayed"
''').encode())
    env={**os.environ,'LEAN_PATH':d}
    def run(*args):
        z=sp.run(lean+['-j','1','-DwarningAsError=true',*args],cwd=d,env=env,capture_output=True)
        if z.returncode or z.stderr:
            print((z.stdout+z.stderr).decode()[-1200:])
            raise ValueError(z.returncode)
        return z.stdout.decode().strip()
    out=run('-o','Measured128.olean','Measured128.lean')
    print('Measured128.lean',hashlib.sha256(raw).hexdigest())
    print(out,flush=True)
    lines=out.splitlines()
    assert len(lines)==2
    for s,n in zip(lines,('measured','return_price')):
        assert s.startswith("'Filter128.Arithmetic."+n+"' ")
        if 'depends on axioms:' in s:
            assert set(s.split('[')[1][:-1].split(', '))<={'propext','Quot.sound','Classical.choice'}
        else:assert 'does not depend on any axioms' in s
    assert run('--run','Driver.lean')=='replayed'
print('PASS explicit replay of Measured128, imports trusted')
