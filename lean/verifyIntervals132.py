"""Compile the two interval modules and replay its declarations, trusting Lean's imports."""
from pathlib import Path as P
import os,tempfile,subprocess as sp,hashlib,sys
if "LEAN_PATH" in os.environ:
    os.environ["LEAN_PATH"] = os.pathsep.join(os.path.abspath(v) for v in os.environ["LEAN_PATH"].split(os.pathsep) if v)

if not __debug__:raise ValueError
import contextlib
data=P(__file__).resolve().parent.parent/"computations"
sys.path.insert(0,str(data))
import re
lean=['elan','run',P('lean-toolchain').read_text().strip(),'lean']
prefix=P(sp.check_output(lean+['--print-prefix'],text=True).strip())
lib=(prefix/'src/lean/LeanChecker.lean').read_text(encoding='utf8')
head=lib[:lib.index('unsafe def replayFromFresh')]
assert 'env.replay newConstants' in head
with tempfile.TemporaryDirectory() as d:
    dst=P(d)
    env={**os.environ,'LEAN_PATH':d+os.pathsep+os.environ['LEAN_PATH']}
    def run(*args):
        z=sp.run(lean+['-j','1','-DwarningAsError=true',*args],cwd=d,env=env,capture_output=True)
        if z.returncode or z.stderr:
            print((z.stdout+z.stderr).decode()[-1200:])
            raise ValueError(z.returncode)
        return z.stdout.decode().strip()
    src=[P('endpoints131/Intervals131.lean'),P('endpoints132/Readings132.lean')]
    with contextlib.chdir(data):
        import sample132
        regenerated=sample132.source(sample132.endpoints()).encode()
    assert src[1].read_bytes()==regenerated
    count=0
    for f in src:
        raw=f.read_bytes()
        assert not re.search(rb'\b(sorry|unsafe|axiom|admit|native_decide)\b',raw),f
        (dst/f.name).write_bytes(raw)
        out=run('-o',f.stem+'.olean',f.name)
        print('PASS',f.name,hashlib.sha256(raw).hexdigest())
        print(out,flush=True)
        decl=re.findall(r'^(?:theorem|lemma) (\S+)',raw.decode(),re.M)
        registered=re.findall(r'^#print axioms (\S+)',raw.decode(),re.M)
        assert sorted(decl)==sorted(registered),f
        lines=out.splitlines()
        assert len(lines)==len(decl),lines
        for s,n in zip(lines,registered):
            assert s.split("'")[1].split('.')[-1]==n,s
            if 'depends on axioms:' in s:
                assert set(s.split('[')[1][:-1].split(', '))<={'propext','Quot.sound','Classical.choice'},s
            else:assert 'does not depend on any axioms' in s
        count+=len(lines)
    driver=head+'\nunsafe def main : IO Unit := do\n  initSearchPath (← findSysroot)\n'+''.join('  replayFromImports '+chr(96)+f.stem+'\n' for f in src)+'  IO.println "replayed"\n'
    (dst/'Driver.lean').write_bytes(driver.encode())
    assert run('--run','Driver.lean')=='replayed'
print('PASS explicit replay of Intervals131 and Readings132, imports trusted,',count,'statements including dependency')
