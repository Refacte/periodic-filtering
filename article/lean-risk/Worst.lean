import Model
import Attaining
import PhysicalUpper
namespace Periodic.Worst
noncomputable section
open Model Horizon Grid Quartic Realization
set_option maxHeartbeats 1800000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {x : Path}
variable {b e : ℕ → ℝ} {A : ℝ}

def estimate (b y : ℕ → ℝ) := ∑' j, b j * y j

def outcomes (p : ℝ → ℝ) (b : ℕ → ℝ) (A : ℝ) : Set ℝ :=
  {r | ∃ (f : ℝ → ℝ) (e : ℕ → ℝ), signal f ∧ (∀ j, |e j| ≤ A) ∧
    |target p f - estimate b (fun j => f j + e j)| = r}

theorem noise (hb : Summable b) (he : ∀ i, |e i| ≤ A) :
    Summable (fun i => b i * e i) := by
  refine Summable.of_norm_bounded (hb.abs.mul_left A) ?_
  intro i
  rw [Real.norm_eq_abs,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)

theorem split (hb : Summable b) (he : ∀ i, |e i| ≤ A) {f : ℝ → ℝ}
    (hf : Summable (fun i => b i * f i)) :
    estimate b (fun j => f j + e j) = (∑' j, b j * f j) + ∑' j, b j * e j := by
  simp only [estimate,mul_add,hf.tsum_add (noise hb he)]

theorem total (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hx : admits (5*k) x) :
    HasSum (coeff s a l k x) 1 := by
  simpa using Realization.affine s a l ha hl hn hk hx.1 hx.2 1 0

theorem summable (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hx : admits (5*k) x)
    {f : ℝ → ℝ} (hf : signal f) (he : ∀ i, |e i| ≤ A) :
    Summable (fun j : ℕ => coeff s a l k x j * (f j + e j)) := by
  obtain ⟨u,hu,hv,hg,_⟩ := prolong hf (Hat.profile s a l)
  have b := (PhysicalUpper.signal ha hl hn hk hx hu hv).2.1
  simp_rw [hg] at b
  simpa only [mul_add] using b.add (noise (total ha hl hn hk hx).summable he)

theorem upper (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hx : admits (5*k) x)
    {f : ℝ → ℝ} (hf : signal f) (he : ∀ i, |e i| ≤ A) :
    |target (Hat.profile s a l) f - estimate (coeff s a l k x) (fun j => f j + e j)| ≤
      A + Link.risk s a l k x (2*A) := by
  obtain ⟨u,hu,hv,hg,hu'⟩ := prolong hf (Hat.profile s a l)
  have hb := total ha hl hn hk hx
  have hu₁ := (PhysicalUpper.signal ha hl hn hk hx hu hv).2.1
  have hu₂ := PhysicalUpper.bound ha hl hn hk hx hu hv
  simp_rw [hg] at hu₁ hu₂
  rw [← hu',split hb.summable he hu₁,← sub_sub]
  refine (abs_sub _ _).trans ((add_le_add hu₂ (Risk.error_upper hb.summable he)).trans_eq ?_)
  rw [Risk.noise_floor hb, Link.risk]
  ring

theorem attain (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hx : admits (5*k) x) (hA : 0 ≤ A) :
    A + Link.risk s a l k x (2*A) ∈ outcomes (Hat.profile s a l) (coeff s a l k x) A := by
  let b := coeff s a l k x
  let e := fun i => -A * Risk.signChoice (b i)
  have he (i : ℕ) : |e i| ≤ A := by
    simp [e,abs_mul,Risk.sign_unit,abs_of_nonneg hA]
  have hv (i : ℕ) : b i * e i = -A * |b i| := by
    unfold e; rw [← Risk.sign_value (b i)];ring
  have hb : HasSum b 1 := total ha hl hn hk hx
  let p := Hat.profile s a l
  let Q := Bank.build s a l k x
  obtain ⟨f,hf,hlf,hv'⟩ := Attaining.exists_signal (Hat.profile_cont s a l)
    (Balance.strict ha hn) Q
  obtain ⟨_,hs,_,_,_,eq⟩ := PhysicalUpper.signal ha hl hn hk hx hf hlf
  refine ⟨f,e,Model.restrict hf hlf,he,?_⟩
  change target p f = (∑' j : ℕ, b j * f j) +
    ∑' j, Physical.error (Physical.cells p) (Physical.cells f) Q j at eq
  change |target p f - estimate b _| = _
  rw [eq,split hb.summable he hs,add_sub_add_left_eq_sub]
  rw [tsum_congr hv,tsum_congr hv']
  rw [tsum_mul_left,neg_mul,sub_neg_eq_add,abs_of_nonneg]
  · rw [Risk.noise_floor hb]
    unfold Link.risk b Q
    ring
  · refine add_nonneg (tsum_nonneg ?_) (mul_nonneg hA (tsum_nonneg (fun _ => abs_nonneg _)))
    intro j
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)

theorem exact (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hx : admits (5*k) x) (hA : 0 ≤ A) :
    IsGreatest (outcomes (Hat.profile s a l) (coeff s a l k x) A)
      (A + Link.risk s a l k x (2*A)) := by
  refine ⟨attain ha hl hn hk hx hA,?_⟩
  rintro _ ⟨f,e,hf,he,rfl⟩
  exact upper ha hl hn hk hx hf he

#print axioms noise
#print axioms split
#print axioms total
#print axioms summable
#print axioms upper
#print axioms attain
#print axioms exact
end
end Periodic.Worst
