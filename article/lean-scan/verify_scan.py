"""Rebuild every local source, check theorem dependencies, and replay the kernel.
Run under 'lake env python -B verify_scan.py' with mathlib already compiled.
"""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = (ROOT / 'lean-toolchain').read_text().strip()
LEAN = ['elan', 'run', TOOLCHAIN, 'lean']
MODULES = {'Taut136': 9, 'Corridor': 6, 'Endpoint': 16, 'Suffix': 4, 'Coherent': 7,
           'Strip': 8, 'Pin': 6, 'Deque': 6, 'Scan': 8, 'Ends': 6,
           'Machine': 3, 'Realtime': 3, 'Charges': 6, 'Joint': 5}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
if not __debug__ or sys.argv[1:] not in ([], ['--emit']):
    raise SystemExit('Use python -B verify_scan.py [--emit] with assertions enabled')
if not os.environ.get('LEAN_PATH'):
    raise SystemExit('Run within the pinned Lake environment')
paths = [str(Path(t).resolve()) for t in os.environ['LEAN_PATH'].split(os.pathsep) if t]
prefix = Path(subprocess.check_output(LEAN + ['--print-prefix'], text=True).strip())
source = (prefix / 'src/lean/LeanChecker.lean').read_text(encoding='utf8')
head = source[:source.index('unsafe def replayFromFresh')]
assert 'env.replay newConstants' in head and 'replayFromImports' in head
report = ['Toolchain ' + TOOLCHAIN]
with tempfile.TemporaryDirectory() as d:
    dest = Path(d)
    env = dict(os.environ, LEAN_NUM_THREADS='1',
               LEAN_PATH=os.pathsep.join([d, *paths]))

    def run(*args):
        p = subprocess.run(LEAN + ['-j', '1', '-DwarningAsError=true', *args],
                           cwd=dest, env=env, capture_output=True)
        if p.returncode or p.stderr:
            sys.stderr.buffer.write(p.stdout + p.stderr)
            raise RuntimeError('Lean failed')
        return p.stdout.decode('utf8').strip()

    for module, count in MODULES.items():
        name = module + '.lean'
        raw = (ROOT / name).read_bytes().replace(b'\r\n', b'\n')
        assert not re.search(rb'\b(sorry|unsafe|axiom|admit|native_decide)\b', raw)
        (dest / name).write_bytes(raw)
        text = raw.decode('utf8')
        names = re.findall(r'^(?:lemma|theorem) (\w+)', text, re.M)
        registered = re.findall(r'^#print axioms (\w+)', text, re.M)
        assert names == registered and len(set(names)) == count
        results = run('-o', module + '.olean', name).splitlines()
        assert len(results) == count
        namespace = 'Filter136.Taut' if module == 'Taut136' else 'Periodic.Corridor'
        for check, lemma in zip(results, names):
            expected = "'" + namespace + '.' + lemma + "'"
            assert check.startswith(expected + ' ')
            detail = check[len(expected):]
            if detail != ' does not depend on any axioms':
                match = re.fullmatch(r' depends on axioms: \[([^\]]+)\]', detail)
                assert match and set(match[1].split(', ')) <= ALLOWED
        report.append('PASS ' + name + ' ' + hashlib.sha256(raw).hexdigest())
        report.extend(results)

        if module == 'Coherent':
            earlier = (ROOT / 'Checks.log').read_text(encoding='utf-8-sig').splitlines()
            assert report == earlier[:-2]

    # Use the replay routine of the pinned Lean distribution. No changes to
    # imported foundations are attempted. Each listed module is replayed.
    driver = head + '\nunsafe def main : IO Unit := do\n  initSearchPath (← findSysroot)\n'
    driver += ''.join('  replayFromImports ' + chr(96) + n + '\n' for n in MODULES)
    driver += '  IO.println "replayed"\n'
    (dest / 'Replay.lean').write_text(driver, encoding='utf8')
    assert run('--run', 'Replay.lean') == 'replayed'

report.append('PASS kernel replay, 14 local modules with trusted imports')
report.append('PASS 51 scan statements, 42 earlier statements')
if '--emit' not in sys.argv:
    assert (ROOT / 'ScanChecks.log').read_text(encoding='utf-8-sig').splitlines() == report
print('\n'.join(report))
