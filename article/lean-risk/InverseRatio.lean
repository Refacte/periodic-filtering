import InverseMass
import InverseSite
namespace Periodic.InverseRatio
noncomputable section
open InverseRates InverseMass InverseSite
set_option maxHeartbeats 2200000

def q (l : List Block) (i : ℕ) := mass l (i+1) / mass l i

theorem eqWt {i d : ℕ} {l t : List Block}
    (u : line l i = line t (i+1)+d) :
    W l i = W t (i+1) * 2^d := by
  unfold W
  rw [u,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]

theorem next (l : List Block) (i : ℕ) :
    line l i = line l (i+1) + rate l := by
  have h := slope l i (i+1)
  push_cast at h
  linarith only [h]

theorem low {i d : ℕ} {p l u t : List Block}
    (j : p++l=u++t) (hp : ∀ a ∈ p, a.r < i)
    (hl : ∀ a ∈ l, i ≤ a.r) (ht : line l i = line t (i+1)+d) :
    mass (p++l) i ≤ 4*2^d * mass (p++l) (i+1) ∧
    bit d/4 ≤ q (p++l) i := by
  have k := (bracket hp hl).2
  rw [eqWt ht] at k
  have h := InverseMass.lower u t (i+1)
  rw [← j] at h
  have m : mass (p++l) i ≤ 4*2^d * mass (p++l) (i+1) := by
    linarith only [k,mul_le_mul_of_nonneg_right h (show 0 ≤ (2:ℝ)^d by positivity),
      mul_pos (wt t (i+1)) (show 0 < (2:ℝ)^d by positivity)]
  refine ⟨m,?_⟩
  rw [q,le_div_iff₀ (pos _ _),bit]
  field_simp
  linarith only [m]

theorem high {i d : ℕ} {p l u t : List Block}
    (j : p++l=u++t) (hu : ∀ a ∈ u, a.r < i+1)
    (ht : ∀ a ∈ t, i+1 ≤ a.r) (hl : line l i = line t (i+1)+d) :
    q (p++l) i ≤ 4 * bit d := by
  have k := (bracket hu ht).2
  rw [← j] at k
  have h := InverseMass.lower p l i
  rw [eqWt hl] at h
  rw [q,div_le_iff₀ (pos _ _),bit]
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_right k (show 0 ≤ (2:ℝ)^d by positivity),
    mul_pos (wt t (i+1)) (show 0 < (2:ℝ)^d by positivity)]

theorem crossing {a : Block} {p l : List Block}
    (hp : ∀ t ∈ p, t.r < a.r) (hl : ∀ t ∈ l, a.r+1 ≤ t.r) :
    bit (gap (rate l))/4 ≤ q (p++a::l) a.r ∧
    q (p++a::l) a.r ≤ 4 * bit (gap (rate l)) := by
  have j : p++a::l = (p++[a])++l := by simp
  have u : ∀ t ∈ p++[a], t.r < a.r+1 := by
    intro t ht
    simp only [List.mem_append,List.mem_singleton] at ht
    rcases ht with h|rfl
    · exact Nat.lt_succ_of_lt (hp t h)
    · omega
  have v : ∀ t ∈ a::l, a.r ≤ t.r := by
    intro t ht
    rcases List.mem_cons.mp ht with h|h
    · subst t; exact le_rfl
    · exact (Nat.le_succ _).trans (hl t h)
  exact ⟨(low j hp v (anchor a l)).2,high j u hl (anchor a l)⟩

#print axioms eqWt
#print axioms next
#print axioms low
#print axioms high
#print axioms crossing
end
end Periodic.InverseRatio
