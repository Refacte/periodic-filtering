import RowRoot
namespace Periodic.RowEnds
open RowLens RowChain RowRoot
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c d : ℝ} {n : ℕ}

def free := Real.sqrt 2-1

theorem base : 0 < free ∧ free ≤ 1/2 ∧ edge free = 0 := by
  have u := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have v := Real.sqrt_nonneg 2
  unfold free
  refine ⟨by nlinarith,by nlinarith,?_⟩
  rw [formula,show 1/2-(Real.sqrt 2-1) = (1-Real.sqrt 2/2)^2 by linarith only [u],
    Real.sqrt_sq (by nlinarith)]
  linarith only [u]

theorem fixed_data : -(1/2) ≤ edge 0 ∧ 1/2+edge (1/4) = 1/4 := by
  constructor
  · rw [formula]
    linarith only [sq_nonneg (1-Real.sqrt (1/2-0))]
  rw [formula,show (1:ℝ)/2-1/4 = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

theorem free_root (n : ℕ) : ∃ x, free ≤ x ∧ critical n 0 x ∧
    (∀ a, box n a 0 ↔ a ≤ x) ∧ (∀ y, critical n 0 y → y=x) := by
  obtain ⟨x,hx,h⟩ := exists_root (b:=0) (c:=free) (d:=free) n base.1.le
    (by simp [base.2.2]) (by simp) base.2.1 (by rw [base.2.2,add_zero])
  exact ⟨x,hx,h,fun _ => sharp le_rfl h,fun _ e => unique e h⟩

theorem fixed_root (n : ℕ) : ∃ x, 1/2 ≤ x ∧ critical n (1/2) x ∧
    (∀ a, box n a (1/2) ↔ a ≤ x) ∧ (∀ y, critical n (1/2) y → y=x) := by
  obtain ⟨x,hx,h⟩ := exists_root (b:=1/2) (c:=1/2) (d:=1/4) n le_rfl
    (by rw [sub_self]; exact fixed_data.1) (by norm_num) (by norm_num) fixed_data.2.le
  exact ⟨x,hx,h,fun _ => sharp (by norm_num) h,fun _ e => unique e h⟩

theorem drift {x : ℝ} (h : x ≤ 1/2) : x ≤ 1/2+edge x := by
  rw [formula]
  linarith only [Real.sq_sqrt (sub_nonneg.mpr h),sq_nonneg (Real.sqrt (1/2-x)-1/2)]

theorem free_drift {x : ℝ} (l : free ≤ x) (h : x ≤ 1/2) :
    x ≤ free+edge x := by
  let y := Real.sqrt (1/2-x)
  let z := Real.sqrt (1/2-free)
  have t : y ≤ z := Real.sqrt_le_sqrt (by linarith)
  have s : z ≤ 1/2 := by
    have p : 1/4 ≤ free := by
      unfold free
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
    unfold z
    nlinarith only [Real.sq_sqrt (sub_nonneg.mpr base.2.1),p]
  have w := base.2.2
  rw [formula] at w ⊢
  have i : y^2 = 1/2-x := Real.sq_sqrt (sub_nonneg.mpr h)
  have j : z^2 = 1/2-free := Real.sq_sqrt (sub_nonneg.mpr base.2.1)
  change (1-z)^2-1/2 = 0 at w
  change x ≤ free+((1-y)^2-1/2)
  linarith only [w,i,j,mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 1-z-y by linarith)]

theorem escape (hb : 0 ≤ b) (h : b ≤ c) (hs : -b ≤ edge (c-b))
    (delta : ∀ x, c-b ≤ x → x ≤ 1/2 → x ≤ c+edge x)
    (all : ∀ j, box j a b) : a ≤ c := by
  by_contra! p
  have m := growth h hs p.le
  have k (j : ℕ) : a-b ≤ orbit a b j := m (Nat.zero_le j)
  have cap (j : ℕ) : orbit a b j ≤ 1/2 :=
    necessary hb (all j) (fun i _ => by linarith only [k i,h,p]) j le_rfl
  have low (j : ℕ) : (j:ℝ)*(a-c) ≤ orbit a b j := by
    induction j with
    | zero => simp only [orbit,Nat.cast_zero]; linarith
    | succ j ih =>
      rw [orbit,Nat.cast_succ]
      linarith only [ih,delta _ (by linarith only [p,k j]) (cap j)]
  obtain ⟨j,hj⟩ := exists_nat_gt ((1/2)/(a-c))
  linarith only [low j,cap j,(div_lt_iff₀ (sub_pos.mpr p)).mp hj]

theorem free_all : (∀ n, box n a 0) ↔ a ≤ free := by
  refine ⟨escape le_rfl base.1.le (by simp [base.2.2]) (fun x h => free_drift (by simpa using h)),?_⟩
  intro h n
  obtain ⟨x,hx,_,w,_⟩ := free_root n
  exact (w a).mpr (h.trans hx)

theorem fixed_all : (∀ n, box n a (1/2)) ↔ a ≤ 1/2 := by
  refine ⟨escape (by norm_num) le_rfl (by rw [sub_self]; exact fixed_data.1)
    (fun _ _ => drift),?_⟩
  intro h n
  obtain ⟨x,hx,_,w,_⟩ := fixed_root n
  exact (w a).mpr (h.trans hx)

#print axioms base
#print axioms fixed_data
#print axioms free_root
#print axioms fixed_root
#print axioms drift
#print axioms free_drift
#print axioms escape
#print axioms free_all
#print axioms fixed_all
end
end Periodic.RowEnds
