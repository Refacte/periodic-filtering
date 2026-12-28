"""Compile the four new modules with their local dependency and replay its declarations, trusting Lean's imports."""
from pathlib import Path as P
import os,tempfile,subprocess as sp,hashlib,sys
if "LEAN_PATH" in os.environ:
    os.environ["LEAN_PATH"] = os.pathsep.join(os.path.abspath(v) for v in os.environ["LEAN_PATH"].split(os.pathsep) if v)

if not __debug__:raise ValueError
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
    src=[P('Innovation129.lean')]+[P('formal130')/(s+'130.lean') for s in ['Budget','Station','Tail','Blocks']]
    assert set(src[1:])==set(P("formal130").glob("*.lean"))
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
        if f in src[1:]:count+=len(lines)
    driver=head+'\nunsafe def main : IO Unit := do\n  initSearchPath (← findSysroot)\n'+''.join('  replayFromImports '+chr(96)+f.stem+'\n' for f in src)+'  IO.println "replayed"\n'
    (dst/'Driver.lean').write_bytes(driver.encode())
    assert run('--run','Driver.lean')=='replayed'
print('PASS explicit replay of Innovation129 and four new modules, imports trusted,',count,'new statements')
