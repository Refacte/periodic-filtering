import Quartic
import Taper

open Periodic.Grid Periodic.Shell Periodic.Assemble Periodic.Quartic Finset
namespace Periodic.Bank
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*}

def total (s : Finset ι) (a l : ι → ℝ) := ∑ i ∈ s, Taper.scale (a i) (l i)
def build (s : Finset ι) (a l : ι → ℝ) (k : ℕ) (x : Path) : Path :=
  fun j => x j + Taper.bank s a l k j

/-- The densities here are the slow comparison scales, not the
curvatures used for the actual integrals. The hats include all poles. -/
structure Match (s : Finset ι) (a l : ι → ℝ) (α : ℝ) (p d : Data) (k : ℕ) : Prop where
  full : ∀ j, d.density j = Taper.slowBank s a l α j
  recent : ∀ j, p.density j = (1-Taper.cut (((j:ℝ)-4*k)/k))*d.density j
  hats : ∀ j, d.hats j = p.hats j + Taper.bankHats s a l k j

theorem raise_budget {d : Data} {k : ℕ} {c C A B : ℝ}
    (b : Bounds d k c C A) (h : A ≤ B) : Nonempty (Bounds d k c C B) :=
  ⟨{b with total := b.total.trans h}⟩

theorem combine {s : Finset ι} {a l : ι → ℝ} {α : ℝ} {k : ℕ} {p d : Data}
    (h : Match s a l α p d k) (x : Path) (j : ℕ) :
    deviation d (build s a l k x) j =
    deviation p x j + Taper.bankError s a l α k j := by
  simp only [build,deviation,ideal,h.recent,h.full,Taper.bankError]
  ring

theorem contribution {s : Finset ι} {a l : ι → ℝ} {α : ℝ} {k : ℕ} {p d : Data}
    (h : Match s a l α p d k) (ha : ∀ i ∈ s, 0 ≤ a i) (hk : 1 ≤ k)
    (x : Path) (j : ℕ) :
    Moments.weights p.hats x j ≤ Moments.weights d.hats (build s a l k x) j := by
  have v := Taper.bank_taps s a l ha hk j
  unfold Moments.weights at v ⊢
  rw [h.hats]
  unfold build
  linarith

theorem affine_build {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {x M : Path} {m : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (hk : 1 ≤ k)
    (h : HasSum M 1) (h1 : HasSum (Moments.first M) m)
    (hz : x 0 = 0) (hx : Summable x) (hx1 : Summable (Moments.first x)) (u v : ℝ) :
    HasSum (fun j => Moments.weights M (build s a l k x) j * (u + v * (j:ℝ))) (u + v*m) := by
  have ht := (Taper.bank_bound s a l ha hl (α:=1/4) (by norm_num) le_rfl hk).1
  refine Moments.affine h h1 ?_ (hx.add ht) ?_ u v
  · simp [hz,Taper.bank_zero s a l ha hk (Nat.zero_le _)]
  · have t := hx1.add (Taper.bank_first s a l ha hl k)
    exact t.congr (fun i => by simp [Moments.first,mul_add])

def reserve (α L : ℝ) := 32*(L + Taper.constant α)

theorem inflate {α L S R eps : ℝ} {k : ℕ} (hL : 0 ≤ L)
    (hS : 0 ≤ S) (hs : S ≤ 32*R) (he : 0 ≤ eps) :
    L*S/(k:ℝ)^4 ≤ reserve α L * budget R eps k ∧
    Taper.constant α*S/(k:ℝ)^4 ≤ reserve α L * budget R eps k := by
  have ht : 0 ≤ Taper.constant α := by unfold Taper.constant; positivity
  have h := mul_le_mul_of_nonneg_left hs (add_nonneg hL ht)
  have v := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (k:ℝ)^4)
  have g : (L + Taper.constant α)*S/(k:ℝ)^4 ≤ reserve α L * budget R eps k := by
    apply v.trans
    unfold reserve budget
    rw [mul_add (32*_) (R/_)]
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_of_eq (by ring)
  exact ⟨le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : L ≤ L + Taper.constant α) hS) (by positivity)) g,
    le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : Taper.constant α ≤ L + Taper.constant α) hS)
      (by positivity)) g⟩

/-- Uniform quartic estimate given the recovery facts and local cell
comparisons. The threshold is chosen before the bank or noise. -/
theorem uniform (α c C L : ℝ) (hα : 0 < α) (hu : α ≤ 1/4)
    (hc : 0 < c) (hC : 0 < C) (hL : 0 ≤ L) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (s : Finset ι) (a l : ι → ℝ)
      (_ : ∀ i ∈ s, 0 ≤ a i) (_ : ∀ i ∈ s, 0 < l i)
      (p d : Data) (D R eps : ℝ) (u : Problems p d k D R)
      (_ : Match s a l α p d k) (_ : total s a l ≤ 32*R)
      (_ : Bounds p k c C (L*total s a l/(k:ℝ)^4))
      (_ : Bounds d k c C (L*total s a l/(k:ℝ)^4))
      (x : Path), Summable x → admits (5*k) x → 0 ≤ eps →
      trueCost p x D ≤ u.base + eps →
      0 ≤ trueCost d (build s a l k x) D - R ∧
      trueCost d (build s a l k x) D - R ≤
        upper c C (reserve α L) * (R/(k:ℝ)^4 + eps) := by
  obtain ⟨n,hdec⟩ := eventual hc hC
  refine ⟨max n 3,?_⟩
  intro k hk s a l ha hl p d D R eps u hm hs bp bd x hx had he hex
  have hk' : 1 ≤ k := by omega
  have hS : 0 ≤ total s a l := by
    refine sum_nonneg (fun i hi => div_nonneg (ha i hi) ?_)
    exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl i hi).le)
  obtain ⟨ht,hf,htot⟩ := Taper.bank_bound s a l ha hl hα hu hk'
  obtain ⟨hb,hw⟩ := inflate (α:=α) (k:=k) hL hS hs he
  obtain ⟨bp'⟩ := raise_budget bp hb
  obtain ⟨bd'⟩ := raise_budget bd hb
  refine comparison (a:=build s a l k x) u (by omega) bp' bd' (hdec k (by omega))
    he (by unfold reserve Taper.constant; positivity) hx had hex (hx.add ht) ?_
    (contribution hm ha hk' x) ⟨_,hf,combine hm x,htot.trans hw⟩
  intro j hj
  simp only [build,Taper.bank_zero s a l ha hk' hj,add_zero]

#print axioms raise_budget
#print axioms combine
#print axioms contribution
#print axioms affine_build
#print axioms inflate
#print axioms uniform
end
end Periodic.Bank

