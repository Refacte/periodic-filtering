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
    for l in P('read133.log').read_text().splitlines():
        if not re.match(r'^\d+ center,',l):continue
        j=int(l.split()[0])
        data=re.findall(r'\[[^\]]+\]',l)
        assert len(data)==6
        v=interval(data[-2])[0]*1000000
        w=interval(data[-1])[1]*1000000
        if j<=323: rows[j]=(v//1-1,-((-w)//1)+1)
        else: assert j==324 and v<0<w
    assert list(rows)==list(range(229,324))
    assert rows[229][1]<0 and all(rows[j][0]>0 for j in range(230,324))
    return [rows[j] for j in range(229,324)]
def source(data):
    assert len(data)==95
    return """import Intervals131
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
open Filter131.Intervals
namespace Filter133.Readings
set_option maxRecDepth 24000
set_option maxHeartbeats 0

-- The pair at index zero encloses 10^6 X_229.
def table : List (ℤ × ℤ) := [
"""+',\n'.join(f'  ({lo}, {hi})' for lo,hi in data)+"""]
def lo (j : ℕ) : ℤ := (table[j-229]?.getD (0,0)).1
def hi (j : ℕ) : ℤ := (table[j-229]?.getD (0,0)).2
def band : Finset ℕ := (Finset.range 70).image (fun j => j+252)

def headBand : Finset ℕ := (Finset.range 94).image (fun j => j+230)

theorem signs : hi 229 < 0 ∧ ∀ k ∈ headBand, 0 < lo k := by decide +kernel

theorem certified_head (X : ℕ → ℝ) (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k) :
    X 229 < 0 ∧ ∀ k ∈ headBand, 0 < X k := by
  constructor
  · have he : (hi 229 : ℝ) < 0 := by exact_mod_cast signs.1
    linarith
  · intro k hk
    have he : 0 < (lo k : ℝ) := by exact_mod_cast signs.2 k hk
    linarith [hl k hk]

theorem interval_member {k : ℕ} (hk : 230 ≤ k) (hu : k ≤ 323) : k ∈ headBand := by
  apply Finset.mem_image.mpr
  exact ⟨k-230, Finset.mem_range.mpr (by omega), by omega⟩

def positiveFrom (X : ℕ → ℝ) (n : ℕ) : Prop := ∀ k, n ≤ k → 0 < X k

theorem onset (X : ℕ → ℝ) (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k)
    {n : ℕ} (h : positiveFrom X n) (hmin : ∀ m, positiveFrom X m → n ≤ m) :
    n = 230 ∨ 325 ≤ n := by
  have he := certified_head X hh hl
  have hn : 229 < n := lt_of_not_ge fun h' => (not_lt_of_ge he.1.le) (h 229 h')
  by_cases hb : 325 ≤ n
  · exact Or.inr hb
  left
  have hall : positiveFrom X 230 := by
    intro k hk
    by_cases h' : k ≤ 323
    · exact he.2 k (interval_member hk h')
    · exact h k (by omega)
  exact le_antisymm (hmin 230 hall) (by omega)

theorem entry : ∀ k ∈ band, 252 ≤ k ∧ k ≤ 321 ∧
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

theorem lower_table : ∀ k ∈ band,
    40000*(weight (k : ℤ)*1000001) < 100000*margin (k : ℤ) (lo (k+1)) (hi (k-1)) 1000001 := by
  decide +kernel

theorem lower_gap (X c : ℕ → ℝ) {k : ℕ} (h : k ∈ band) (hc : 0 < c k)
    (hlo : (lo (k+1) : ℝ) ≤ 1000000 * X (k+1))
    (hhi : 1000000 * X (k-1) ≤ (hi (k-1) : ℝ))
    (hC : 1000000 * c k ≤ 1000001) :
    40000/100000 < gap k (X (k+1)) (X (k-1)) (c k) := by
  have hk : 252 ≤ (k : ℤ) := by exact_mod_cast (entry k h).1
  have hb := gap_gt_int (S:=1000000) (P:=40000) (Q:=100000) (x:=X (k+1)) (y:=X (k-1))
    hk hc (by decide) (by simpa using hlo) (by simpa using hhi) (by simpa using hC)
    (by decide) (by decide) (lower_table k h)
  simpa using hb

theorem last_endpoints : 15000000 < lo 323 ∧ hi 321 < 21500000 := by decide +kernel

theorem last_reset (x y c : ℝ) (h₁ : (lo 323 : ℝ) ≤ 1000000*x)
    (h₂ : 1000000*y ≤ (hi 321 : ℝ)) (hc : 1 ≤ c) (hc' : 1000000*c ≤ 1000001) :
    6 < centered 322 x c ∧ centered 320 y c < 10 ∧
    1 < centered 322 x c - 1/2 * centered 320 y c := by
  have he : (15000000 : ℝ) < (lo 323 : ℝ) := by exact_mod_cast last_endpoints.1
  have hf : (hi 321 : ℝ) < (21500000 : ℝ) := by exact_mod_cast last_endpoints.2
  have hp : 0 < c := by linarith
  have a : 6 < centered 322 x c := by
    unfold centered
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by norm_num; positivity)]
    linarith
  have b : centered 320 y c < 10 := by
    unfold centered
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num; positivity)]
    linarith
  exact ⟨a, b, by linarith⟩

#print axioms last_endpoints
#print axioms last_reset

#print axioms lower_table
#print axioms lower_gap
#print axioms interval_member
#print axioms onset
#print axioms signs
#print axioms certified_head
#print axioms entry
#print axioms exact_debit
end Filter133.Readings
"""
if __name__=='__main__':
    target=P('../lean/endpoints133/Readings133.lean')
    data=endpoints()
    assert all(lo<=hi for lo,hi in data)
    raw=source(data).encode()
    if sys.argv[1:]==['--write']:target.write_bytes(raw)
    assert target.read_bytes()==raw
    for j,(lo,hi) in enumerate(data,229):
        if j>=277:print(j,lo,hi)
    print('PASS signed endpoints rounded outward at 10^-6 and literal Lean source')
