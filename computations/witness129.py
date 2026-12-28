"""Independent Decimal and dyadic reconstruction for a kernel integer check."""
from pathlib import Path as P
from decimal import Decimal,localcontext
from fractions import Fraction as Q
import json,sys
from evidence129 import audit
from more128 import indices
assert __debug__
def num(line):
    with localcontext() as ctx:
        ctx.prec=240
        x,y=map(Decimal,line.split(' upper bound [')[1].rstrip(']').split(' +/- '))
        z=(x+y).scaleb(1300)
        assert z==int(z)>0
        return int(z)
def xy(line,i):
    j,a,b,c,d=map(int,line.split()[2:])
    assert i==j and min(b,d)>=-4200
    return (a<<(4200+b),c<<(4200+d))
def source():
    root=P('circle129')
    d=audit(root,mutate=False)
    paths={r['i']:root/r['file'] for r in map(json.loads,(root/'runs.jsonl').read_text().splitlines()) if r['ok']}
    lines=[]
    for i in range(215):
        a=paths[i].read_text().splitlines()
        j,k=xy(a[1],i)
        u,v=xy(a[2],i)
        T,R,F=map(num,a[3:6])
        assert d[i][:3]==tuple(Q(t,10**1300) for t in (R,T,F))
        assert d[i][3]==Q((u-j)**2+(v-k)**2,2**8400)
        assert d[i][4]==(Q(u,2**4200),Q(v,2**4200))
        lines.append(f'({i}, {R}, {T}, {F}, {abs(u-j)}, {abs(v-k)})')
    return """import Init
namespace Filter129.Arithmetic
set_option maxRecDepth 16000
set_option maxHeartbeats 0
abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

-- R,T,F in units of 10^(-1300), shifts in units of 2^(-4200).
def rows : List Row := [
"""+',\n'.join(lines)+"""]

def prior : List Nat := """+str(indices)+"""
def check : List Row → Nat → Nat → Nat → Bool
  | [], i, c, total =>
    i == 215 && c == 188 && decide (total < 429 * 4 * 10^92)
  | (j,r,t,f,x,y) :: l, i, c, total =>
    let w := if i == 0 then 1 else 2
    let fee := 23900000000*r+11500000*t+4*f
    j == i && decide (r < 10^120) && decide (t < 10^124) && decide (f < 10^120) &&
    decide ((x*x+y*y) * 10^2336 < 68^2 * 2^8400) &&
    check l (i+1) (if prior.contains i then c else c+1) (total+w*fee)

theorem measured : check rows 0 0 0 = true := by decide +kernel

-- Return charge for the old transform, in units of 10^(-1208), clearing 1000.
theorem return_price :
    (501*68*10^40 + 4000 : Nat) < 1000*3429*10^38 := by
  decide +kernel

#print axioms measured
#print axioms return_price
end Filter129.Arithmetic
"""
if __name__=='__main__':
    p=P('../lean/arithmetic129/Measured129.lean')
    assert sys.argv[1:] in ([],['--write'])
    b=source().encode()
    if sys.argv[1:]:
        p.parent.mkdir(exist_ok=True)
        p.write_bytes(b)
    assert p.read_bytes()==b
    print('PASS 215 indexed rows, Decimal vs rational upper bounds, dyadics and Lean source')
