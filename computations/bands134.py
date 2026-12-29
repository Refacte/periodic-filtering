"""Connect the conditional scores to the old signs and check the original prediction factors."""
from pathlib import Path as P
from fractions import Fraction as F
import sys,re,hashlib
assert __debug__
def generate(rows):
    assert [n for n,a,b in rows]==list(range(271,371))
    def lower(k):
        r=F(k-21,k+3)
        x=F(rows[k-270][1]*226*227,(k-1)*(k-2)*100000100)
        y=F(rows[k-272][2]*226*227,(k-3)*(k-4)*100000100)
        return x-r*y-1+r
    m=min(lower(k) for k in range(272,370))
    a=m*10**6
    floor=-((-a.numerator)//a.denominator)-1
    assert 0<floor<1000000
    s="""import Score134
import Readings133

open Filter131.Intervals Filter133.Readings Filter134.Score
namespace Filter134.Bands
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 0

-- Separate input. The gap test uses both endpoints at scale 10^8.
def endpoints : List (ℤ × ℤ) := [
"""+',\n'.join('  (%d, %d)'%(a,b) for _,a,b in rows)+"""]
def l (n : ℕ) : ℤ := (endpoints[n-271]?.getD (0,0)).1
def u (n : ℕ) : ℤ := (endpoints[n-271]?.getD (0,0)).2
def active : Finset ℕ := (Finset.range 98).image (fun i => i+272)
def charge (k n d a b : Nat) : Prop :=
  b * 9 * 21000 * 145 * (197392089*4096*21000)^k * 4200 * 1155000^(2*n) * 2006 <
    a * (10000000*2450)^k * Filter134.Dots.fac (k-1) * 4503063779 *
    (d*d*21000)^n * 1000
theorem terminal :
    21000 < 145^2 ∧ 2000 * 1000000 < 2006 * (1000000-2161) ∧
    charge 369 1176 30760 235 (10^11) ∧ charge 543 2001 24620 61 (10^37) := by
  unfold charge
  decide +kernel

theorem check : ∀ k ∈ active,
    NUM*(weight (k : ℤ)*100000100) <
    1000000*margin (k : ℤ) (l (k+1)) (u (k-1)) 100000100 := by
  decide +kernel

theorem original {k : ℕ} {x y c : ℝ} (hk : 272 ≤ k) (ht : k ≤ 369)
    (hc : 0 < c) (hl : (l (k+1) : ℝ) ≤ 100000000*x)
    (hu : 100000000*y ≤ (u (k-1) : ℝ)) (hb : 100000000*c ≤ 100000100) :
    NUM/1000000 < gap k x y c := by
  have mem : k ∈ active := Finset.mem_image.mpr
    ⟨k-272, Finset.mem_range.mpr (by omega), by omega⟩
  have hm := gap_gt_int (k:=(k:ℤ)) (S:=100000000) (P:=NUM) (Q:=1000000) (x:=x) (y:=y)
    (by omega) hc (by decide) (by simpa using hl) (by simpa using hu) (by simpa using hb)
    (by decide) (by decide) (check k mem)
  simpa using hm

theorem response {k : ℕ} {x y c v : ℝ} (hk : 272 ≤ k) (ht : k ≤ 369)
    (hc : 0 < c) (hl : (l (k+1) : ℝ) ≤ 100000000*x)
    (hu : 100000000*y ≤ (u (k-1) : ℝ)) (hb : 100000000*c ≤ 100000100)
    (he : gap k x y c - 235/100000000000 ≤ v) :
    (NUM-1:ℝ)/1000000 < v := by
  linarith only [original hk ht hc hl hu hb,he]

-- The following two theorems do not use the table above.
def identified (X G : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 270 ≤ k → k ≤ 369 →
    226*227*X (k+1) = ((k:ℝ)-1)*(k-2:ℝ)*G k ∧
    (numerator k : ℝ) ≤ (G k+11/1000) * (denominator k : ℝ)

theorem head (X G : ℕ → ℝ)
    (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k)
    (hx : identified X G) :
    X 229 < 0 ∧ ∀ n, 230 ≤ n → n ≤ 370 → 0 < X n := by
  obtain ⟨hneg,hpos⟩ := certified_head X hh hl
  refine ⟨hneg,?_⟩
  intro n hn hu
  by_cases he : n ≤ 323
  · exact hpos n (interval_member hn he)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hk : 270 ≤ k := by omega
  have ht : k ≤ 369 := by omega
  obtain ⟨hid,hscore⟩ := hx k hk ht
  have hp : 0 < G k := (reserve k hk ht (G k) 0 (by norm_num) hscore).1
  have h : (270:ℝ) ≤ k := by exact_mod_cast hk
  have ht' := mul_pos (mul_pos (show 0 < (k:ℝ)-1 by linarith)
    (show 0 < (k:ℝ)-2 by linarith)) hp
  rw [← hid] at ht'
  exact pos_of_mul_pos_right ht' (by norm_num)

theorem earliest (X G : ℕ → ℝ)
    (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k)
    (hx : identified X G) {n : ℕ} (h : positiveFrom X n)
    (hmin : ∀ m, positiveFrom X m → n ≤ m) :
    n = 230 ∨ 372 ≤ n := by
  have hp := head X G hh hl hx
  have hn : 229 < n := lt_of_not_ge fun h' => (not_lt_of_ge hp.1.le) (h 229 h')
  by_cases hb : 372 ≤ n
  · exact Or.inr hb
  left
  have hall : positiveFrom X 230 := by
    intro m hm
    by_cases h' : m ≤ 370
    · exact hp.2 m hm h'
    · exact h m (by omega)
  exact le_antisymm (hmin 230 hall) (by omega)

#print axioms terminal
#print axioms check
#print axioms response
#print axioms original
#print axioms head
#print axioms earliest
end
end Filter134.Bands
"""
    return s.replace('NUM',str(floor))
if __name__=='__main__':
    rows=[tuple(map(int,l.split()[1:])) for l in P("read134.log").read_text().splitlines() if l.startswith("X ")]
    s=generate(rows).encode('utf8')
    p=P('../lean/dots134/Bands134.lean')
    if '--write' in sys.argv:p.write_bytes(s)
    assert p.read_bytes()==s
    print('PASS literal interval source and gap in millionths',re.search(rb'    (\d+)\*\(weight',s)[1].decode())
    print('PASS source hash',hashlib.sha256(s).hexdigest())

