import RowChain
namespace Periodic.RowRoot
open RowLens RowChain
noncomputable section
set_option maxHeartbeats 2500000
variable {a b c d x y : ℝ} {n : ℕ}

theorem monotone (hx : -(1/2) ≤ x) (h : x ≤ y) : edge x ≤ edge y := by
  rw [formula,formula]
  have e := Real.sqrt_le_sqrt (show 1/2-y ≤ 1/2-x by linarith)
  have f := Real.sqrt_le_sqrt (show 1/2-x ≤ 1 by linarith)
  rw [Real.sqrt_one] at f
  exact sub_le_sub (pow_le_pow_left₀ (by linarith) (by linarith) 2) le_rfl

theorem smooth (b : ℝ) (n : ℕ) : Continuous (fun a => orbit a b n) := by
  induction n with
  | zero =>
    simp only [orbit]
    fun_prop
  | succ j ih =>
    simp only [orbit,formula]
    exact continuous_id'.add
      (((continuous_const.sub (continuous_const.sub ih).sqrt).pow 2).sub continuous_const)

theorem compare (h : x < y) (hx : ∀ j ≤ n, 0 ≤ orbit x b j) :
    orbit x b n < orbit y b n := by
  induction n with
  | zero => simp only [orbit]; linarith
  | succ j ih =>
    rw [orbit,orbit]
    exact add_lt_add_of_lt_of_le h
      (monotone (by linarith only [hx j (by omega)]) (ih (fun i hi => hx i (by omega))).le)

theorem growth (h : b ≤ c) (hs : -b ≤ edge (c-b)) (a0 : c ≤ a) :
    Monotone (orbit a b) := by
  apply monotone_nat_of_le_succ
  have k : -b ≤ edge (a-b) :=
    hs.trans (monotone (by linarith) (by linarith))
  suffices ∀ j, a-b ≤ orbit a b j ∧ orbit a b j ≤ orbit a b (j+1) from fun j => (this j).2
  intro j
  induction j with
  | zero => simp only [orbit]; constructor <;> linarith
  | succ j ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    change a+edge (orbit a b j) ≤ a+edge (orbit a b (j+1))
    exact add_le_add le_rfl (monotone (by linarith only [ih.1,h,a0]) ih.2)

def critical (n : ℕ) (b a : ℝ) : Prop :=
  (∀ j ≤ n, 0 ≤ orbit a b j ∧ orbit a b j ≤ 1/2) ∧ orbit a b n = 1/2

theorem unique (p : critical n b x) (q : critical n b y) : x = y := by
  rcases lt_trichotomy x y with t|t|t
  · have r := compare t (fun j h => (p.1 j h).1)
    linarith only [r,p.2,q.2]
  · exact t
  have r := compare t (fun j h => (q.1 j h).1)
  linarith only [r,p.2,q.2]

theorem sharp (hb : 0 ≤ b) (h : critical n b x) :
    box n a b ↔ a ≤ x := by
  constructor
  · intro z
    by_contra! w
    have g : ∀ j ≤ n, 0 ≤ orbit a b j := fun j k =>
      (h.1 j k).1.trans (compare w (fun i e => (h.1 i (e.trans k)).1)).le
    have l := necessary hb z g n le_rfl
    have m := compare w (fun i e => (h.1 i e).1)
    linarith only [m,l,h.2]
  intro w r hr
  have z := (criterion hb (fun i e => (h.1 i e).1)).mpr (fun i e => (h.1 i e).2)
  exact z r (fun j e => (hr j e).trans w)

theorem exists_root (n : ℕ) (h : b ≤ c) (hs : -b ≤ edge (c-b))
    (init : c-b ≤ d) (hb : d ≤ 1/2) (cap : c+edge d ≤ d) :
    ∃ a, c ≤ a ∧ critical n b a := by
  have upper : orbit c b n ≤ d := by
    induction n with
    | zero => exact init
    | succ j ih =>
      have w := growth h hs le_rfl (Nat.zero_le j)
      rw [orbit] at w
      rw [orbit]
      exact (add_le_add (le_refl c) (monotone (by linarith) ih)).trans cap
  have k : c ≤ 1/2+b := by linarith
  have g := growth h hs k (Nat.zero_le n)
  rw [orbit] at g
  have high : 1/2 ≤ orbit (1/2+b) b n := by linarith only [g]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc k (smooth b n).continuousOn
    (show (1/2:ℝ) ∈ Set.Icc _ _ from ⟨upper.trans hb,high⟩)
  have m := growth h hs ha.1
  refine ⟨a,ha.1,?_,he⟩
  intro j hj
  have z := m (Nat.zero_le j)
  rw [orbit] at z
  exact ⟨by linarith only [z,ha.1,h],(m hj).trans he.le⟩

#print axioms monotone
#print axioms smooth
#print axioms compare
#print axioms growth
#print axioms unique
#print axioms sharp
#print axioms exists_root
end
end Periodic.RowRoot
