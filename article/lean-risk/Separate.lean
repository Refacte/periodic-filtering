import Risk
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Periodic.Separate
noncomputable section
open Finset Filter Topology
set_option maxHeartbeats 1500000

/-- Right directional derivative of the negative part at a tap. -/
def slope (b y : ℝ) : ℝ :=
  if b < 0 then -y else if 0 < b then 0 else max (-y) 0

def choice (D b y : ℝ) : ℝ :=
  if b < 0 then -D else if 0 < b then 0 else if y < 0 then -D else 0

theorem scalar {D : ℝ} (hD : 0 ≤ D) (b y : ℝ) :
    -D ≤ choice D b y ∧ choice D b y ≤ 0 ∧ b * choice D b y = D * Risk.loss b ∧
      choice D b y * y = D * slope b y := by
  rcases lt_trichotomy b 0 with h|rfl|h
  · simp only [choice,slope,if_pos h,Risk.loss,max_eq_left (neg_nonneg.mpr h.le)]
    exact ⟨le_rfl,neg_nonpos.mpr hD,by ring,by ring⟩
  · by_cases h : y < 0
    · simp [choice,slope,h,Risk.loss,max_eq_left (neg_nonneg.mpr h.le),hD]
    · simp [choice,slope,h,Risk.loss,max_eq_right (neg_nonpos.mpr (le_of_not_gt h)),hD]
  · simp [choice,slope,h,not_lt.mpr h.le,Risk.loss,max_eq_right (neg_nonpos.mpr h.le),hD]

abbrev V := ℕ → ℝ

def face (D : ℝ) (b : V) : Set V :=
  {z | ∀ i, -D ≤ z i ∧ z i ≤ 0 ∧ b i * z i = D * Risk.loss (b i)}

theorem closed_box (D : ℝ) (b : V) : IsCompact (face D b) := by
  have he : face D b = Set.Icc (fun _ : ℕ => -D) (fun _ => (0:ℝ)) ∩
      ⋂ i, {z : V | b i * z i = D * Risk.loss (b i)} := by
    ext z
    simp only [face,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨⟨fun i => (h i).1,fun i => (h i).2.1⟩,fun i => (h i).2.2⟩,
      fun h i => ⟨h.1.1 i,h.1.2 i,h.2 i⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iInter fun i =>
    isClosed_eq (continuous_const.mul (continuous_apply i)) continuous_const)

theorem convex_box (D : ℝ) (b : V) : Convex ℝ (face D b) := by
  intro x hx y hy a c ha hc hs i
  obtain ⟨lx,ux,ex⟩ := hx i
  obtain ⟨ly,uy,ey⟩ := hy i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine ⟨?_,?_,?_⟩
  · calc
      -D = a * (-D) + c * (-D) := by rw [← add_mul,hs,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left lx ha) (mul_le_mul_of_nonneg_left ly hc)
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha ux) (mul_nonpos_of_nonneg_of_nonpos hc uy)
  · rw [mul_add,mul_left_comm (b i) a,mul_left_comm (b i) c,ex,ey,← add_mul,hs,one_mul]

def residual (m n : ℕ) (grad : V) (T : ℕ → V) (z : V) : V :=
  ∑ j ∈ range n, (grad j + ∑ i ∈ range m, z i * T i j) • (Pi.single j 1 : V)

theorem residual_at (m n : ℕ) (grad : V) (T : ℕ → V) (z : V) (r : ℕ) :
    residual m n grad T z r = if r < n then grad r + ∑ i ∈ range m, z i * T i r else 0 := by
  simp [residual,sum_apply,Pi.single_apply]

theorem compact_residual (m n : ℕ) (grad : V) (T : ℕ → V) (D : ℝ) (b : V) :
    IsCompact (residual m n grad T '' face D b) := by
  refine (closed_box D b).image (continuous_pi fun j => ?_)
  simp only [residual_at]
  by_cases h : j < n
  · simp only [if_pos h]
    exact continuous_const.add (continuous_finset_sum _ fun i _ =>
      (continuous_apply i).mul continuous_const)
  · simp only [if_neg h]
    exact continuous_const

theorem convex_residual (m n : ℕ) (grad : V) (T : ℕ → V) (D : ℝ) (b : V) :
    Convex ℝ (residual m n grad T '' face D b) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a c ha hc hs
  refine ⟨_,convex_box D b hx hy ha hc hs,?_⟩
  ext j
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,residual_at]
  by_cases h : j < n
  · simp only [if_pos h,add_mul,mul_assoc,sum_add_distrib,
      ← mul_sum]
    linear_combination -(grad j) * hs
  · simp [h]

theorem multipliers (m n : ℕ) (b grad : ℕ → ℝ) (T : ℕ → ℕ → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ u : ℕ → ℝ, 0 ≤ (∑ j ∈ range n, grad j*u j) +
      D*(∑ i ∈ range m, slope (b i) (∑ j ∈ range n, T i j*u j))) :
    ∃ z : ℕ → ℝ, (∀ i < m, -D ≤ z i ∧ z i ≤ 0 ∧ b i * z i = D * Risk.loss (b i)) ∧
      ∀ j < n, grad j + (∑ i ∈ range m, z i*T i j)=0 := by
  by_cases hc : (0 : V) ∈ residual m n grad T '' face D b
  · obtain ⟨z,hz,he⟩ := hc
    refine ⟨z,fun i _ => hz i,fun j hj => ?_⟩
    simpa only [residual_at,if_pos hj,Pi.zero_apply] using congrFun he j
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_closed_point (convex_residual m n grad T D b)
    (compact_residual m n grad T D b).isClosed hc
  let u : V := fun j => f (Pi.single j 1)
  let y : V := fun i => ∑ j ∈ range n, T i j*u j
  let z : V := fun i => choice D (b i) (y i)
  have hz : z ∈ face D b := by
    intro i
    obtain ⟨p,q,e,_⟩ := scalar hD (b i) (y i)
    exact ⟨p,q,e⟩
  have hneg := (hf _ ⟨z,hz,rfl⟩).trans hr
  rw [map_zero] at hneg
  have he : f (residual m n grad T z) =
      (∑ j ∈ range n, grad j*u j) + D*(∑ i ∈ range m, slope (b i) (y i)) := by
    simp only [residual,map_sum,map_smul,smul_eq_mul]
    change (∑ j ∈ range n, (grad j + ∑ i ∈ range m, z i*T i j)*u j) = _
    simp only [add_mul,sum_add_distrib,sum_mul,mul_assoc]
    congr 1
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_sum]
    exact (scalar hD (b i) (y i)).2.2.2
  exact (not_le.mpr hneg (he.symm ▸ h u : 0 ≤ f (residual m n grad T z))).elim

#print axioms scalar
#print axioms closed_box
#print axioms convex_box
#print axioms residual_at
#print axioms compact_residual
#print axioms convex_residual
#print axioms multipliers
end
end Periodic.Separate
