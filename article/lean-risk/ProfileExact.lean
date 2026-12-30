import ProfileStart
namespace Periodic.ProfileExact
noncomputable section
open Set ProfileCell ProfileUnique ProfileD ProfileList ProfileStart
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000

def lo : ℕ → ℝ
  | 0 => u
  | n+1 => v (L (n+1))
def hi : ℕ → ℝ
  | 0 => w
  | n+1 => v (H (n+1))

theorem data (n : ℕ) : box (L n) = true ∧ box (H n) = true ∧ L n ≤ H n ∧
    minus (H n) (L (n+1)) (H (n+2)) (p₁ n) (q₁ n) = true ∧
    plus (L n) (H (n+1)) (L (n+2)) (p₂ n) (q₂ n) = true := by
  have h := ProfileList.all n
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem faces : ProfileFaces.Faces lo hi := by
  refine ⟨?_,by norm_num [lo,u],by norm_num [hi,w],
    hedge.trans_lt (small (data 0).2.1).2,?_,?_,?_⟩
  · intro n
    cases n with
    | zero => norm_num [lo,hi,u,w]
    | succ n =>
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr (data (n+1)).2.2.1) (by norm_num)
  · intro n
    exact ⟨(small (data (n+1)).1).1,(small (data (n+1)).2.1).2⟩
  · intro n
    cases n with
    | zero => exact lower
    | succ n =>
      have he : ProfileFaces.ordinate n (hi n) ≤ v (H n) := by
        cases n with
        | zero => exact hedge
        | succ n => simp [ProfileFaces.ordinate,hi]
      have hf := low (data n).2.1 (data (n+1)).1 (data (n+2)).2.1 (data n).2.2.2.1
      exact (add_le_add (ProfileOrder.mono he (le_refl (v (L (n+1))))).2 le_rfl).trans hf
  · intro n
    cases n with
    | zero => exact upper
    | succ n =>
      have he : v (L n) ≤ ProfileFaces.ordinate n (lo n) := by
        cases n with
        | zero => exact ledge
        | succ n => simp [ProfileFaces.ordinate,lo]
      have hf := high (data n).1 (data (n+1)).2.1 (data (n+2)).1 (data n).2.2.2.2
      exact hf.trans (add_le_add (ProfileOrder.mono he (le_refl (v (H (n+1))))).2 le_rfl)

theorem profile : ∃! q : ℝ × (ℕ → ℝ), Solution q.1 q.2 := ProfileFaces.unique faces

theorem enclosure {r : ℝ} {X : ℕ → ℝ} (h : Solution r X) :
    0.000684016857231876833851 < r^2 ∧ r^2 < 0.000684016857231876833852 := by
  obtain ⟨t,x,hx,ht,_,_⟩ := ProfileFaces.existence faces
  rw [parameter h hx]
  have hu : 0 < u := by norm_num [u]
  have h1 := pow_le_pow_left₀ hu.le (show u ≤ t from ht.1) 2
  have h2 := pow_le_pow_left₀ (hu.le.trans ht.1) (show t ≤ w from ht.2) 2
  exact ⟨lt_of_lt_of_le (by norm_num [u]) h1,lt_of_le_of_lt h2 (by norm_num [w])⟩

#print axioms data
#print axioms faces
#print axioms profile
#print axioms enclosure
end
end Periodic.ProfileExact
