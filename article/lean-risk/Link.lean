import Conclusion
import CheapBank
import Physical
import Exhaustion
import Realization

open Periodic.Assemble Periodic.Shell Periodic.Grid Periodic.Quartic Periodic.Bank Periodic.Regularity
namespace Periodic.Link
noncomputable section
set_option maxHeartbeats 1600000

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}
variable {p d : Data} {k : ℕ} {D R α : ℝ}

def integral (f : ℝ → ℝ) (j : ℕ) (u v : ℝ) :=
  ∫ t in (0:ℝ)..1, |Physical.kernel (Physical.cells f j) u v t|

theorem agreement {f : ℝ → ℝ} (hf : Continuous f) (x : Path) (j : ℕ) :
    Physical.tap (Physical.cells f) x j = Moments.weights (Hat.hat f) x j ∧
    Physical.cost (Physical.cells f) x j =
      Local.normCell (Physical.kernel (Physical.cells f j) 0 0) (x j) (x (j+1)) := by
  constructor
  · unfold Physical.tap
    rw [Physical.triangular hf]
    rfl
  · rw [Physical.by_height]
    rfl

theorem early {k j : ℕ} (s : Finset ι) (a l : ι → ℝ) (_hk : 1 ≤ k) (hj : j < 4*k) :
    integral (Hat.profile s a l) j = integral (Hat.recent s a l k) j := by
  have he (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      Physical.cells (Hat.recent s a l k) j x = Physical.cells (Hat.profile s a l) j x := by
    have h : (j:ℝ)+1 ≤ 4*k := by exact_mod_cast (show j+1 ≤ 4*k from hj)
    have hx' : ((j:ℝ)+x-4*k)/k ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by positivity)
    simp only [Physical.cells,Hat.recent,Taper.before hx',sub_zero,one_mul]
  have hh (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      Physical.primitive (Physical.primitive (Physical.cells (Hat.recent s a l k) j)) x =
      Physical.primitive (Physical.primitive (Physical.cells (Hat.profile s a l) j)) x := by
    unfold Physical.primitive
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx.1] at ht
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le ht.1] at hu
    exact he _ ⟨hu.1,hu.2.trans (ht.2.trans hx.2)⟩
  funext u v
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
  simp only [Physical.kernel,hh t ht,hh 1 ⟨by norm_num,le_rfl⟩]

theorem taps {x y : Path} (hx : Summable x) (hy : Summable y) :
    Summable (Moments.weights y x) := by
  have h : Summable (fun j => x (j-1)) := by
    apply (summable_nat_add_iff 1).mp
    simp only [Nat.add_sub_cancel]
    exact hx
  exact ((hy.add (hx.mul_left 2)).sub h).sub (shift hx 1)

/-- The remaining variational input. The full finite minima refer to
the explicit clipped cut cost, including its terminal half hat. -/
structure Window (s : Finset ι) (a l : ι → ℝ) (p d : Data) (k : ℕ) (α D R : ℝ) where
  pos : 0 < R
  exactWidth : d.width = min D (1/8)
  same : d.width = p.width
  base : ℝ
  full : Exhaustion.Records d R
  clip : ∀ v, admits (5*k) v → base ≤ cost p v
  trial : base ≤ ∑' i, Cheap.mass (Hat.profile s a l) i
  witness : (∑' i, Cheap.mass (Hat.profile s a l) (2*i)) -
            (∑' i, Cheap.mass (Hat.profile s a l) (2*i+1)) ≤ R
  scale : total s a l ≤ 32 * R
  cells : d.cell = integral (Hat.profile s a l)
  cells' : p.cell = integral (Hat.recent s a l k)
  hats : d.hats = Hat.hat (Hat.profile s a l)
  hats' : p.hats = Hat.hat (Hat.recent s a l k)
  ref : ∀ j, d.density j = Taper.slowBank s a l α j
  ref' : ∀ j, p.density j = (1-Taper.cut (((j:ℝ)-4*k)/k))*d.density j
  prefixChord : Chord p k R
  fullChord : Chord d k R

def recover (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (g : Window s a l p d k α D R) : Problems p d k D R where
  pos := g.pos.le
  width := g.exactWidth.trans_le (min_le_left _ _)
  same := g.same
  base := g.base
  cheap := (CheapBank.cheap_profile ha hl g.witness g.trial g.scale).2.2
  clip := g.clip
  last := by
    intro i hi
    have h : 1 ≤ ((i:ℝ)-4*k)/k := by
      have hv : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
      have h' : 5*(k:ℝ) ≤ i := by exact_mod_cast hi
      rw [le_div_iff₀ hv]
      linarith
    simp only [g.ref',Taper.after h,sub_self,zero_mul]
  floor := fun _ hv h0 => Exhaustion.floor g.full hv h0
  approx := Exhaustion.approx g.full g.pos hk
  moments := by
    intro v hv
    rw [g.hats,g.hats']
    refine ⟨taps hv ?_,taps hv (Hat.total_mass s a l hl).summable⟩
    apply (summable_nat_add_iff (5*k+1)).mp
    simp only [Realization.recent_zero s a l k (Nat.le_add_left (5*k+1) _) hk]
    exact summable_zero
  cells := by
    intro j hj
    rw [g.cells,g.cells']
    exact early s a l hk hj
  hats := by
    intro j hj
    rw [g.hats,g.hats',Hat.split_hats s a l hk,Taper.bankHats_zero s a l hk hj,add_zero]
  minor := by
    intro j
    rw [g.ref']
    exact mul_le_of_le_one_left (d.nonneg j) (sub_le_self _ (Taper.cut_mem _).1)
  prefixChord := g.prefixChord
  fullChord := g.fullChord

/-- Cost of the actual assembled filter. -/
def risk (s : Finset ι) (a l : ι → ℝ) (k : ℕ) (x : Path) (D : ℝ) :=
  (∑' j, Physical.cost (Physical.cells (Hat.profile s a l)) (build s a l k x) j)
    + D * Risk.penalty (Realization.coeff s a l k x)

theorem identify {x : Path} (g : Window s a l p d k α D R)
    (ht : Summable (Realization.coeff s a l k x))
    (hs : Summable (row d (build s a l k x))) :
    trueCost d (build s a l k x) D = risk s a l k x D := by
  have hb : Summable (Moments.weights d.hats (build s a l k x)) := by
    rw [g.hats]
    exact ht
  have hh := (Risk.summable_loss hb).mul_left d.width
  have hc : Summable (fun j => d.cell j (build s a l k x j) (build s a l k x (j+1))) := by
    exact (hs.sub hh).congr (fun j => by simp [row,penalty])
  rw [Conclusion.objective _ _ _ hc hb,g.hats,g.cells]
  rfl

theorem estimate (α L M : ℝ) (hα : 0 < α) (hu : α ≤ 1/4) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (s : Finset ι) (a l : ι → ℝ)
      (_ : ∀ i ∈ s, 0 ≤ a i) (_ : ∀ i ∈ s, 0 < l i)
      (p d : Data) (D R eps : ℝ) (g : Window s a l p d k α D R)
      (_ : Sites s a l p k L M) (_ : Sites s a l d k L M)
      (x : Path), admits (5*k) x → 0 ≤ eps → trueCost p x D ≤ g.base + eps →
      0 ≤ risk s a l k x D - R ∧ risk s a l k x D - R ≤
        upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  obtain ⟨n,hn⟩ := Conclusion.quartic (ι:=ι) α L M hα hu hL hM
  refine ⟨max 1 n,?_⟩
  intro k hk s a l ha hl p d D R eps g gp gd x hx he hval
  have h : 1 ≤ k := by omega
  have hs := Exhaustion.finite hx
  have hb : Summable (build s a l k x) := hs.add (Taper.bank_bound s a l ha hl hα hu h).1
  have ht : Summable (Realization.coeff s a l k x) := taps hb (Hat.total_mass s a l hl).summable
  rw [← identify g ht (gd.sums _ hb)]
  exact hn k (by omega) s a l ha hl p d D R eps (recover ha hl h g)
    g.hats g.hats' g.ref g.ref' g.scale gp gd x hs hx he hval

#print axioms agreement
#print axioms early
#print axioms taps
#print axioms identify
#print axioms estimate
end
end Periodic.Link
