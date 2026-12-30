import ClipChord
import TentCost
import ShapeInt
namespace Periodic.ArcCost
noncomputable section
open Set MeasureTheory Frame ClipChord
set_option maxHeartbeats 2000000
variable {K D W J : ℝ → ℝ} {P g l r : ℝ}

def mismatch (K J : ℝ → ℝ) := Icc (0:ℝ) 1 ∩ {t | sg (K t) ≠ sg (J t)}

def energy (K J : ℝ → ℝ) :=
  ∫ t in (0:ℝ)..1, (K t-J t)*(sg (K t)-sg (J t))

theorem measured (h : Continuous K) (k : Continuous J) : MeasurableSet (mismatch K J) := by
  have a : Measurable (fun t => sg (K t)) :=
    Measurable.ite (measurableSet_lt h.measurable measurable_const) measurable_const measurable_const
  have b : Measurable (fun t => sg (J t)) :=
    Measurable.ite (measurableSet_lt k.measurable measurable_const) measurable_const measurable_const
  exact measurableSet_Icc.inter (measurableSet_eq_fun a b).compl

theorem restrict (h : Continuous K) (k : Continuous J) {f : ℝ → ℝ}
    (off : ∀ t, sg (K t) = sg (J t) → f t = 0) :
    (∫ t in (0:ℝ)..1, f t) = ∫ t in mismatch K J, f t := by
  have a := measured h k
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ t in Icc (0:ℝ) 1, (mismatch K J).indicator f t := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      by_cases b : sg (K t) = sg (J t)
      · have z : t ∉ mismatch K J := fun u => u.2 b
        rw [indicator_of_notMem z, off t b]
      · exact (indicator_of_mem (show t ∈ mismatch K J from ⟨ht,b⟩) f).symm
    _ = _ := by
      rw [setIntegral_indicator a,inter_eq_self_of_subset_right
        (show mismatch K J ⊆ Icc 0 1 from inter_subset_left)]

theorem formula (h : Continuous K) (k : Continuous J) :
    energy K J = ∫ t in mismatch K J, 2*(|K t|+|J t|) := by
  unfold energy
  rw [restrict h k (f:=fun t => (K t-J t)*(sg (K t)-sg (J t)))
    (fun t z => by simp [z])]
  apply setIntegral_congr_fun (measured h k)
  intro t ht
  have z : sg (K t) ≠ sg (J t) := ht.2
  change (K t-J t)*(sg (K t)-sg (J t)) = 2*(|K t|+|J t|)
  by_cases a : K t < 0 <;> by_cases b : J t < 0
  · simp [sg,a,b] at z
  · rw [abs_of_neg a,abs_of_nonneg (not_lt.mp b)]
    simp only [sg,a,b,ite_true,ite_false]
    ring
  · rw [abs_of_neg b,abs_of_nonneg (not_lt.mp a)]
    simp only [sg,a,b,ite_true,ite_false]
    ring
  · simp [sg,a,b] at z

/-- An arbitrary measurable subset of the unit cell. -/
theorem charge (c : Local.Cell K D W) (hp : 0 ≤ P)
    (bound : ∀ x ∈ Ioo (0:ℝ) 1, P ≤ W x) (h : Arc K l r)
    (hg : 0 ≤ g) (width : g ≤ r-l)
    {S : Set ℝ} (ms : MeasurableSet S) (ss : S ⊆ Icc (0:ℝ) 1) :
    P*g*(volume.real S)^2 ≤ 32 * ∫ t in S, |K t| := by
  have f := TentCost.cost ms ss l r
  have z : Continuous (near l r) :=
    (continuous_id'.sub continuous_const).abs.min (continuous_id'.sub continuous_const).abs
  have u : (∫ t in S, P*g/4 * near l r t) ≤ ∫ t in S, |K t| := by
    apply setIntegral_mono_on ((continuous_const.mul z).integrableOn_Icc.mono_set ss)
      (c.cont.abs.integrableOn_Icc.mono_set ss) ms
    exact fun t ht => barrier c hp bound h width (ss ht)
  rw [integral_const_mul] at u
  change (volume.real S)^2 / 8 ≤ ∫ t in S, near l r t at f
  linarith only [u,mul_le_mul_of_nonneg_left f (mul_nonneg hp hg)]

theorem cell (c : Local.Cell K D W) (hp : 0 ≤ P)
    (bound : ∀ x ∈ Ioo (0:ℝ) 1, P ≤ W x) (h : Arc K l r)
    (hg : 0 ≤ g) (width : g ≤ r-l) (k : Continuous J) :
    P*g*(volume.real (mismatch K J))^2 ≤ 16*energy K J := by
  have ms := measured c.cont k
  have ss : mismatch K J ⊆ Icc 0 1 := inter_subset_left
  have u := charge c hp bound h hg width ms ss
  rw [formula c.cont k,integral_const_mul]
  have a : (∫ t in mismatch K J, |K t|) ≤ ∫ t in mismatch K J, |K t|+|J t| := by
    apply setIntegral_mono_on (c.cont.abs.integrableOn_Icc.mono_set ss)
      ((c.cont.abs.add k.abs).integrableOn_Icc.mono_set ss) ms
    exact fun t _ => le_add_of_nonneg_right (abs_nonneg (J t))
  linarith only [a,u]

#print axioms measured
#print axioms restrict
#print axioms formula
#print axioms charge
#print axioms cell
end
end Periodic.ArcCost
