import Suffix
import Charges

/-! The same online scan computes the suffix minima under the monotone
normalized budget condition, including the affine family of Section 969. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1800000

def affineBudget (r : Path) (a : ℝ) : Path :=
  fun i => a^2*((1-r i)/(1+r i))

theorem affine_positive {r : Path} {n : ℕ} (a : ℝ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) :
    ∀ i < n, 0 ≤ affineBudget r a i := by
  intro i hi
  have h := (hr i hi).1
  exact mul_nonneg (sq_nonneg a) (div_nonneg (sub_nonneg.mpr (hr i hi).2.le) (by positivity))

theorem affine_rate {r : Path} {n : ℕ} (a : ℝ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (i : ℕ) (hi : i < n) :
    affineBudget r a i / width r i = a^2*(gainAt r (i+1)/(1+r i))^2 := by
  have hu := (hr i hi).1
  have hv : 0 < 1-r i := sub_pos.mpr (hr i hi).2
  have q := gainAt_pos hr (Nat.succ_le_of_lt hi)
  rw [affineBudget,width_eq hr hi,show 1-r i^2=(1-r i)*(1+r i) by ring]
  field_simp

theorem affine_falls {r : Path} {n : ℕ} (a : ℝ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) : ∀ i, i+1 < n →
      affineBudget r a (i+1)/width r (i+1) ≤ affineBudget r a i/width r i := by
  intro i h
  have hi : i < n := by omega
  have y := (hr i hi).1
  have x := (hr (i+1) h).1
  have g := gainAt_pos hr (Nat.succ_le_of_lt hi)
  have dj := gainAt_pos hr (Nat.succ_le_of_lt h)
  rw [affine_rate a hr _ h, affine_rate a hr _ hi]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : gainAt r (i+1+1) = gainAt r (i+1)*r (i+1) := prod_range_succ _ _
  rw [e,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ g.le
  linarith only [mul_le_mul_of_nonneg_left (hr i hi).2.le x.le,(hr (i+1) h).2]

theorem feed_suffix {Q} (o : Ops Q) (r b q : Path) (B z : ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B)
    (rates : ∀ i, i+1 < n → b (i+1)/width r (i+1) ≤ b i/width r i) :
    ∀ m, 0 < m → m ≤ n → ∃ w η, feed o r b q B z m = some w ∧
      Admissible r b B n η ∧ Suffix r b B m η ∧ state r q η z m = w.out ∧
      ∀ δ, Suffix r b B m δ → w.out ≤ state r q δ z m := by
  intro m hm mn
  obtain ⟨w,g,_,⟨η,v,f⟩,k⟩ := feed_minima o r b q B z n hr hb hB m hm mn
  obtain ⟨Y,_,h,l⟩ := exact_suffix r b q B z n m hm mn hr hb hB
    (fun i hi => rates i (hi.trans_le mn))
  refine ⟨w,η,g,v,fun i hi => v i m hi mn,f,?_⟩
  exact fun δ hd => (k _ h).trans (l δ hd)

theorem feed_affine {Q} (o : Ops Q) (r q : Path) (a B z : ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hB : 0 ≤ B) :
    let b := affineBudget r a
    ∀ m, 0 < m → m ≤ n → ∃ w η, feed o r b q B z m = some w ∧
      Admissible r b B n η ∧ Suffix r b B m η ∧ state r q η z m = w.out ∧
      ∀ δ, Suffix r b B m δ → w.out ≤ state r q δ z m :=
  feed_suffix o r _ q B z n hr (affine_positive a hr) hB (affine_falls a hr)
#print axioms affine_positive
#print axioms affine_rate
#print axioms affine_falls
#print axioms feed_suffix
#print axioms feed_affine
end
end Periodic.Corridor
