import Regularity
import Hat

open Periodic.Grid Periodic.Shell Periodic.Assemble Periodic.Quartic
open Periodic.Regularity Periodic.Bank
namespace Periodic.Conclusion
noncomputable section
set_option maxHeartbeats 1200000

variable {ι : Type*} {k : ℕ} {s : Finset ι} {a l : ι → ℝ}

theorem affine {x : Path} (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hm : ∑ i ∈ s, a i / l i = 1) (hk : 1 ≤ k) (had : admits (5*k) x)
    (u v : ℝ) :
    HasSum (fun j => Moments.weights (Hat.hat (Hat.profile s a l)) (build s a l k x) j *
      (u + v * (j:ℝ))) (u + v * ∑ i ∈ s, a i / l i / l i) := by
  have h := Hat.total_mass s a l hl
  rw [hm] at h
  have hx : Summable x := by
    apply (summable_nat_add_iff (5*k)).mp
    simp only [had.2 _ (Nat.le_add_left (5*k) _)]
    exact summable_zero
  have hx1 : Summable (Moments.first x) := by
    apply (summable_nat_add_iff (5*k)).mp
    simp only [Moments.first,had.2 _ (Nat.le_add_left (5*k) _),mul_zero]
    exact summable_zero
  exact affine_build ha hl hk h (Hat.total_first s a l hl) had.1 hx hx1 u v

/-- Match an actual physical cell at zero heights to the initial
chord estimate. -/
theorem from_chords (d : Data) (k : ℕ) (R : ℝ)
    (kernel : ℕ → ℝ → ℝ) (hk : ∀ j, Continuous (kernel j))
    (hrep : ∀ j u v, d.cell j u v = Local.normCell (kernel j) u v)
    (hW : 0 ≤ d.width)
    (hfinite : Summable (fun j => 4 * d.cell j 0 0 + |ideal d j|))
    (hscale : rest (fun j => 4 * d.cell j 0 0 + |ideal d j|) k ≤ 64 * R) :
    Nonempty (Chord d k R) := by
  refine ⟨⟨_,hfinite,hscale,?_,?_⟩⟩
  · intro x j
    unfold row
    rw [hrep]
    have hn : 0 ≤ Local.normCell (kernel j) (x j) (x (j+1)) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _)
    exact add_nonneg hn (mul_nonneg hW (Risk.loss_bounds _).1)
  · intro x j _
    unfold row
    rw [hrep,hrep]
    have hy : 0 ≤ penalty d x j := mul_nonneg hW (Risk.loss_bounds _).1
    linarith [Local.left_chord (hk j) (x j) (x (j+1))]

/-- The real objective uses the full, combined sequence of taps. -/
theorem objective (d : Data) (D : ℝ) (x : Path)
    (h : Summable (fun j => d.cell j (x j) (x (j+1))))
    (ht : Summable (Moments.weights d.hats x)) :
    trueCost d x D =
      (∑' j, d.cell j (x j) (x (j+1))) + D * Risk.penalty (Moments.weights d.hats x) := by
  unfold trueCost cost row toll penalty
  rw [h.tsum_add ((Risk.summable_loss ht).mul_left _),tsum_mul_left]
  unfold Risk.penalty
  ring

/-- Main conditional result. The caller supplies independent recovery
data, pointwise Taylor / terminal conditions and remainder majorants.
The threshold is uniform in the finite bank, width and choice of prefix.
The computed heights are the actual clamped-septic bank construction. -/
theorem quartic (α L M : ℝ) (hα : 0 < α) (hu : α ≤ 1/4) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (s : Finset ι) (a l : ι → ℝ)
      (_ : ∀ i ∈ s, 0 ≤ a i) (_ : ∀ i ∈ s, 0 < l i)
      (p d : Data) (D R eps : ℝ) (u : Problems p d k D R)
      (_ : d.hats = Hat.hat (Hat.profile s a l))
      (_ : p.hats = Hat.hat (Hat.recent s a l k))
      (_ : ∀ j, d.density j = Taper.slowBank s a l α j)
      (_ : ∀ j, p.density j = (1-Taper.cut (((j:ℝ)-4*k)/k))*d.density j)
      (_ : total s a l ≤ 32*R)
      (_ : Sites s a l p k L M) (_ : Sites s a l d k L M)
      (x : Path), Summable x → admits (5*k) x → 0 ≤ eps →
      trueCost p x D ≤ u.base + eps →
      0 ≤ trueCost d (build s a l k x) D - R ∧
      trueCost d (build s a l k x) D - R ≤
        upper (1/256) 257 (reserve α (3352*L+M)) * (R/(k:ℝ)^4 + eps) := by
  obtain ⟨n,hn⟩ := uniform (ι:=ι) α (1/256) 257 (3352*L+M) hα hu
    (by norm_num) (by norm_num) (by positivity)
  refine ⟨max 2 n,?_⟩
  intro k hk s a l ha hl p d D R eps u hd hp hfull hrecent hs gp gd x hx had he hex
  have hm : Match s a l α p d k := by
    refine ⟨hfull,hrecent,?_⟩
    intro j
    rw [hd,hp]
    exact Hat.split_hats s a l (by omega) j
  obtain ⟨bp⟩ := bounds gp ha hl (by omega) hL
  obtain ⟨bd⟩ := bounds gd ha hl (by omega) hL
  exact hn k (by omega) s a l ha hl p d D R eps u hm hs bp bd x hx had he hex

#print axioms affine
#print axioms from_chords
#print axioms objective
#print axioms quartic
end
end Periodic.Conclusion

