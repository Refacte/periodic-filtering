"""Recheck both tables and selected ordering claims without SciPy."""
import contextlib
import csv
import io
import json
from pathlib import Path
from fractions import Fraction as F
from verify import CASES,full,settings,knots,lower
from realize import run
if not __debug__:raise RuntimeError('Assertions must be enabled')
root=Path(__file__).resolve().parent

def reject_examples(folder):
    a,r,D=settings('UCZ')
    f=json.loads((folder/'UCZ.json').read_text())
    f['ref']['v'][-1]=0.1
    f['D16'][0]['Q'][0]=0.1
    for fail in [lambda: lower(a,r,D,f['ref']),lambda: knots(a,r,f,'D16')]:
        try:fail()
        except AssertionError:continue
        raise RuntimeError('Invalid fixture accepted')

def check():
    folder=root/'standard'
    reject_examples(folder)
    print("PASS malformed endpoint tests",flush=True)
    out=io.StringIO()
    with contextlib.redirect_stdout(out):run(folder,CASES)
    assert out.getvalue().splitlines()==(root/'hardware.csv').read_text().splitlines()
    print("PASS 102 realizations, affine moments and costs",flush=True)
    lines=list(full(folder,CASES))
    assert lines==(root/'certified.csv').read_text().splitlines()
    d={(row['case'],row['rule']):row for row in csv.DictReader(lines)}
    assert len(d)==102
    assert all(F(row['H_hi'])-F(row['H_lo'])<F(1,10**12) and
               F(row['R_hi'])/F(row['R_lo'])-1<F(3,10**8) for row in d.values())
    print("PASS 102 risk intervals, seven minimax brackets",flush=True)
    def beats(name,first,second):
        assert F(d[name,first]['H_hi'])<F(d[name,second]['H_lo'])
    for name in CASES:
        for b in ('32','64'):
            beats(name,'O'+b,'D'+b)
            if name.startswith('U'):
                beats(name,'C'+b,'O'+b)
                beats(name,'C'+b,'S'+b)
    beats('UCZ','D16','O16')
    beats('UCZ','shape','C16')
    beats('UCZ','O128','C128')
    print('PASS matched-budget claims and finite-budget reversals')
if __name__=='__main__':check()

