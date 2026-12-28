"""Rounded endpoints with exact outward decimal parsing. Regenerate the small finite Lean witness."""
from fractions import Fraction as Q
from pathlib import Path as P
import re,sys
assert __debug__
def interval(text):
    a,b=map(Q,text.strip('[]').split(' +/- '))
    assert b>=0
    return a-b,a+b
def endpoints():
    rows={}
    for l in P('read131.log').read_text().splitlines():
        if not re.match(r'^\d+ center,',l):continue
        j=int(l.split()[0])
        data=re.findall(r'\[[^\]]+\]',l)
        assert len(data)==6
        v=interval(data[-2])[0]*1000000
        w=interval(data[-1])[1]*1000000
        rows[j]=(v//1,-((-w)//1))
    assert list(rows)==list(range(229,281))
    assert rows[229][1]<0 and all(rows[j][0]>0 for j in range(230,279))
    return [rows[j] for j in range(251,279)]
def source(data):
    assert len(data)==28
    return """import Intervals131
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
open Filter131.Intervals
namespace Filter131.Readings
set_option maxRecDepth 24000
set_option maxHeartbeats 0

-- The pair at index zero encloses 10^6 X_251.
def table : List (ℤ × ℤ) := [
"""+',\n'.join(f'  ({lo}, {hi})' for lo,hi in data)+"""]
def lo (j : ℕ) : ℤ := (table[j-251]?.getD (0,0)).1
def hi (j : ℕ) : ℤ := (table[j-251]?.getD (0,0)).2
def band : Finset ℕ := (Finset.range 26).image (fun j => j+252)

theorem entry : ∀ k ∈ band, 252 ≤ k ∧ k ≤ 277 ∧
    0 < margin (k : ℤ) (lo (k+1)) (hi (k-1)) 1000001 := by
  decide +kernel

theorem exact_debit (X c : ℕ → ℝ)
    (hc : ∀ k ∈ band, 0 < c k)
    (hp : ∀ k ∈ band, c (k-2) = c k)
    (hlo : ∀ k ∈ band, (lo (k+1) : ℝ) ≤ 1000000 * X (k+1))
    (hhi : ∀ k ∈ band, 1000000 * X (k-1) ≤ (hi (k-1) : ℝ))
    (hC : ∀ k ∈ band, 1000000 * c k ≤ 1000001) :
    (∑ k ∈ band, (max 0 (-(z X c k - ratio k * z X c (k-2))))^2 / (1-(ratio k)^2)) = 0 := by
  have hk : ∀ k ∈ band, 252 ≤ k := fun k h => (entry k h).1
  rw [seq_sum band X c hk hp]
  apply free_sum band X c lo hi (fun _ => 1000001) (S:=1000000) (by decide) hk hc
  · simpa using hlo
  · simpa using hhi
  · simpa using hC
  · exact fun k h => (entry k h).2.2

#print axioms entry
#print axioms exact_debit
end Filter131.Readings
"""
if __name__=='__main__':
    target=P('../lean/endpoints131/Readings131.lean')
    data=endpoints()
    assert all(lo<=hi for lo,hi in data)
    raw=source(data).encode()
    if sys.argv[1:]==['--write']:target.write_bytes(raw)
    assert target.read_bytes()==raw
    for j,(lo,hi) in enumerate(data,251):
        if j>=271:print(j,lo,hi)
    print('PASS signed endpoints rounded outward at 10^-6 and literal Lean source')
