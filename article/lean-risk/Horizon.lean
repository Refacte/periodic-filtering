import Bowl
import Balance
namespace Periodic.Horizon
noncomputable section
open Bowl Set MeasureTheory Filter
open scoped Topology
variable {p f : ℝ → ℝ} {D : ℝ} {N : ℕ}
set_option maxHeartbeats 1500000

def target (p f : ℝ → ℝ) := ∫ x in Ioi (0:ℝ), f x * p x
def tail (p : ℝ → ℝ) (N : ℕ) := ∫ x in Ioi (N:ℝ), p x
def outputs (p : ℝ → ℝ) (D : ℝ) := {v | ∃ f, admissible D f ∧ target p f = v}
def value (p : ℝ → ℝ) (D : ℝ) := sSup (outputs p D)

structure Density (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ t : ℝ, 0 < t → 0 < p t
  finite : IntegrableOn p (Ioi 0)

theorem bank {ι : Type*} {s : Finset ι} {a l : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (hn : (∑ i ∈ s, a i/l i) = 1) :
    Density (Hat.profile s a l) :=
  ⟨Hat.profile_cont _ _ _,fun x _ => Balance.strict ha hn x,Balance.finite hl a 0⟩

theorem finite (hp : Density p) (hf : admissible D f) :
    IntegrableOn (fun x => f x * p x) (Ioi 0) := by
  apply (hp.finite.const_mul (D+1/8)).mono' (hf.1.continuous.mul hp.cont).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have a := envelope hf (le_of_lt ht)
  have b := hp.pos t ht
  have : 0 ≤ D := by linarith [(hf.2.2 0).1,(hf.2.2 0).2]
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_pos b]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [a.1],by linarith [a.2]⟩) b.le

theorem price (hp : Density p) (hf : admissible D f) (N : ℕ) :
    target p f ≤ (∫ x in (0:ℝ)..(N:ℝ), f x * p x) + tail p N / 8 := by
  have hm := Ioi_subset_Ioi (Nat.cast_nonneg (α:=ℝ) N)
  have v := finite hp hf
  have w := v.mono_set hm
  have e := setIntegral_mono_on w ((hp.finite.mono_set hm).const_mul (1/8:ℝ))
    measurableSet_Ioi (fun x hx =>
      mul_le_mul_of_nonneg_right (envelope hf (le_of_lt (hm hx))).2 (hp.pos x (hm hx)).le)
  rw [integral_const_mul] at e
  unfold target tail
  rw [← intervalIntegral.integral_interval_add_Ioi v w]
  linarith

theorem refund (hp : Density p) (hf : admissible D f)
    (hz : ∀ j : ℕ, N ≤ j → f j = 0) :
    (∫ x in (0:ℝ)..(N:ℝ), f x * p x) - tail p N / 8 ≤ target p f := by
  have hm := Ioi_subset_Ioi (Nat.cast_nonneg (α:=ℝ) N)
  have v := finite hp hf
  have w := v.mono_set hm
  have hb (x : ℝ) (hx : x ∈ Ioi (N:ℝ)) : -1/8 ≤ f x := by
    have h := lower hf.1 hf.2.1 (n:=N) (A:=0) (le_of_lt hx) (fun j hj => (hz j hj).ge)
    linarith
  have e := setIntegral_mono_on ((hp.finite.mono_set hm).const_mul (-1/8:ℝ)) w
    measurableSet_Ioi (fun x hx =>
      mul_le_mul_of_nonneg_right (hb x hx) (hp.pos x (hm hx)).le)
  rw [integral_const_mul] at e
  unfold target tail
  rw [← intervalIntegral.integral_interval_add_Ioi v w]
  linarith

theorem nonempty (hd : 0 ≤ D) (p : ℝ → ℝ) : (outputs p D).Nonempty := by
  refine ⟨_,(fun _ => 0),⟨differentiable_const _,?_,?_⟩,rfl⟩
  · simp only [deriv_const']
    apply LipschitzWith.of_dist_le_mul; intro x y; simp
  · intro i; exact ⟨neg_nonpos.mpr hd,le_rfl⟩

theorem bounded (hp : Density p) (D : ℝ) : BddAbove (outputs p D) := by
  refine ⟨tail p 0 / 8,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  simpa using price hp hf 0

theorem below (hp : Density p) (hf : admissible D f) :
    target p f ≤ value p D := le_csSup (bounded hp D) ⟨f,hf,rfl⟩

theorem vanishes (hp : Density p) : Tendsto (tail p) atTop (𝓝 0) := by
  have a := intervalIntegral_tendsto_integral_Ioi 0 hp.finite
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have b := tendsto_const_nhds (x:=∫ t in Ioi (0:ℝ), p t) (f:=atTop (α:=ℕ)) |>.sub a
  rw [sub_self] at b
  refine b.congr' (Eventually.of_forall fun n => ?_)
  dsimp [tail]
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hp.finite (Nat.cast_nonneg n),sub_sub_cancel]

#print axioms bank
#print axioms finite
#print axioms price
#print axioms refund
#print axioms nonempty
#print axioms bounded
#print axioms below
#print axioms vanishes
end
end Periodic.Horizon
