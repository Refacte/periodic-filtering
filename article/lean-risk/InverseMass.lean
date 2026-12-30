import InverseRates
namespace Periodic.InverseMass
noncomputable section
open InverseRates
set_option maxHeartbeats 2000000

def W (l : List Block) (i : ℕ) : ℝ := 2^line l i

def mass : List Block → ℕ → ℝ
  | [], i => W [] i
  | a :: l, i => W (a::l) i + mass l i

theorem wt (l : List Block) (i : ℕ) : 0 < W l i := by
  unfold W
  exact zpow_pos (by norm_num) _

theorem pos (l : List Block) (i : ℕ) : 0 < mass l i := by
  induction l with
  | nil => exact wt [] i
  | cons a l h => exact add_pos (wt (a::l) i) h

theorem lower (p l : List Block) (i : ℕ) : W l i ≤ mass (p++l) i := by
  induction p with
  | nil =>
    cases l with
    | nil => exact le_rfl
    | cons a t => exact le_add_of_nonneg_right (pos t i).le
  | cons a p h =>
    rw [List.cons_append,mass]
    exact h.trans (le_add_of_nonneg_left (wt _ _).le)

theorem leftSum (p l : List Block) (i : ℕ) (h : ∀ a ∈ p, a.r < i) :
    mass (p++l) i ≤ mass l i + W l i := by
  induction p using List.reverseRecOn generalizing l with
  | nil => exact le_add_of_nonneg_right (wt _ _).le
  | append_singleton p a ih =>
    rw [List.append_assoc,List.singleton_append]
    have z := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (InverseRates.right a l i (h a (by simp)))
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at z
    have g := ih (a::l) (fun j hj => h j (by simp [hj]))
    rw [mass] at g
    unfold W at *
    linarith only [z,g]

theorem rightSum (l : List Block) (i : ℕ) (h : ∀ a ∈ l, i ≤ a.r) :
    mass l i ≤ 2 * W l i := by
  induction l with
  | nil => rw [mass]; linarith [wt [] i]
  | cons a l ih =>
    have z := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (InverseRates.left a l i (h a (by simp)))
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at z
    norm_num at z
    specialize ih (fun j hj => h j (by simp [hj]))
    rw [mass]
    have v := wt l i
    unfold W at *
    linarith only [z,ih,v]

theorem bracket {p l : List Block} {i : ℕ}
    (hp : ∀ a ∈ p, a.r < i) (hl : ∀ a ∈ l, i ≤ a.r) :
    W l i ≤ mass (p++l) i ∧ mass (p++l) i ≤ 3 * W l i :=
  ⟨lower p l i,by linarith only [leftSum p l i hp,rightSum l i hl]⟩

theorem probes (p l : List Block) (a : Block)
    (hp : ∀ t ∈ p, t.r < a.r+1) (hl : ∀ t ∈ l, a.r ≤ t.r) :
    2^47 * mass l a.r ≤ 2 * mass (p++a::l) a.r ∧
    mass (p++a::l) (a.r+1) ≤ 2 * mass l (a.r+1) := by
  constructor
  · have z := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (InverseRates.left a l a.r (by omega))
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at z
    norm_num at z
    have m := lower p (a::l) a.r
    have n := rightSum l a.r hl
    unfold W at *
    linarith only [z,m,n]
  · have j := leftSum (p++[a]) l (a.r+1) (by
      intro t ht
      rcases List.mem_append.mp ht with v|v
      · exact hp t v
      · simp only [List.mem_singleton] at v
        subst t
        omega)
    rw [List.append_assoc,List.singleton_append] at j
    have v : W l (a.r+1) ≤ mass l (a.r+1) := lower [] l _
    linarith only [j,v]

#print axioms wt
#print axioms pos
#print axioms lower
#print axioms leftSum
#print axioms rightSum
#print axioms bracket
#print axioms probes
end
end Periodic.InverseMass
