"""Combine both independent ball readers with the observed residual logs."""
import subprocess,sys
if not __debug__:raise RuntimeError
for src in ('pilotcheck127','transfer128'):
    out=subprocess.check_output([sys.executable,'-B',src+'.py','circle128'],text=True,encoding='utf8')
    assert '215' in out
    if src=='transfer128':
        assert 'Mean test for 261 exceeds its allowance' in out and 'logs with terminal replay 261 ' in out
    print(out.strip())
