"""Reconstruct the separate Lean arithmetic input from the recorded decimal and dyadic rows."""
from pathlib import Path
from decimal import Decimal,localcontext
import sys
if not __debug__: raise ValueError
def num(s):
    with localcontext() as ctx:
        ctx.prec=200
        a=s.split(' upper bound ')[1]
        t=a.strip("[]").split(" +/- ")
        assert len(t)==2
        x,r=map(Decimal,t)
        assert 0<=r<x
        b=(x+r).scaleb(1250)
        assert b==int(b)>0
        return int(b)
def xy(line,i):
    n,a,b,c,d=map(int,line.split()[2:])
    assert i==n and min(b,d)>=-4200
    return (a<<(4200+b),c<<(4200+d))
def source():
    lines=[]
    for i in range(215):
        a=Path('circle128',f'pilot{i}v127.txt').read_text(encoding='utf-8-sig').splitlines()
        j,k=xy(a[1],i)
        new=Path('refined128',f'refine{i}.txt')
        extra="none"
        if new.is_file():
            z=new.read_text().splitlines()
            u,v=xy(z[2],i)
            extra=f'some ({num(z[3])}, {num(z[4])}, {abs(j-u)}, {abs(k-v)})'
        lines.append(f'({i}, {num(a[2])}, {num(a[3])}, {extra})')
    return """import Init
namespace Filter128.Arithmetic
set_option maxRecDepth 16000
set_option maxHeartbeats 0

-- Residual upper endpoints in units of 10^(-1250), shifts in units of 2^(-4200).
abbrev Change := Nat × Nat × Nat × Nat
abbrev Row := Nat × Nat × Nat × Option Change
def rows : List Row := [
"""+',\n'.join(lines)+"""]

def check : List Row → Nat → Nat → Nat → Nat → Bool
  | [], i, c, raw, mixed =>
    i == 215 && c == 27 &&
    decide (429 * 168 * 10^75 < raw) &&
    decide (mixed < 429 * 168 * 10^75) &&
    decide (mixed < 429 * 142 * 10^75) &&
    decide ((23900000000 * 142 + 4 * 10000 + 11500000 * 3000 : Nat) < 34290000000 * 100)
  | (j, a, b, opt) :: l, i, c, raw, mixed =>
    let w := if i == 0 then 1 else 2
    j == i && decide (a < 10^79) && decide (b < 10^79) &&
    match opt with
    | none => check l (i+1) c (raw+w*a) (mixed+w*a)
    | some (r,f,x,y) =>
      decide (0 < i) && decide (r < 10^74) && decide (f < 10^74) &&
      decide ((x*x+y*y) * 10^2330 < 2^8400) &&
      check l (i+1) (c+1) (raw+w*a) (mixed+w*10^75)

theorem measured : check rows 0 0 0 0 = true := by decide +kernel

-- Shift and corrected incoming price in units 10^(-1176), clearing 1000.
theorem return_price :
    (501 * 10^11 + 1000 * 23900000000 : Nat) < 1000 * 23900000000 * 10 := by
  decide +kernel

#print axioms measured
#print axioms return_price
end Filter128.Arithmetic
"""
if __name__=='__main__':
    p=Path('../lean/arithmetic128/Measured128.lean')
    assert sys.argv[1:] in ([],['--write'])
    b=source().encode()
    if sys.argv[1:]:
        p.parent.mkdir(exist_ok=True)
        p.write_bytes(b)
    assert p.read_bytes()==b
    print('PASS 215 original and 27 refined Lean rows reproduce the integer input')
