import FaceRestore
import AlternatingRoot
namespace Periodic.FaceColor
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open AlternatingRoot
variable {c : ℕ → Bool} {F : ℕ → Path → ℝ} {L H : Path}

def corner (c : ℕ → Bool) (L H : Path) (b : Bool) : Path :=
  fun j => if c j = b then L j else H j

def colorMono (c : ℕ → Bool) (F : ℕ → Path → ℝ) :=
  ∀ i x y, x i = y i → (∀ j, c j ≠ c i → x j ≤ y j) → F i x ≤ F i y

def tests (c : ℕ → Bool) (L H : Path) (F : ℕ → Path → ℝ) :=
  ∀ i, F i (corner c L H (c i)) ≤ 0 ∧ 0 ≤ F i (corner c H L (c i))

def vary (x : Path) (i : ℕ) (t : ℝ) : Path := fun j => if j = i then t else x j

theorem faces (h : colorMono c F) (s : tests c L H F)
    (u : Path) (hu : ∀ i, u i ∈ Icc (L i) (H i)) (i : ℕ) :
    F i (vary u i (L i)) ≤ 0 ∧ 0 ≤ F i (vary u i (H i)) := by
  constructor
  · refine le_trans (h i _ _ (by simp [vary,corner]) ?_) (s i).1
    intro j v
    have a : j ≠ i := fun e => v (by rw [e])
    simpa [vary,corner,v,a] using (hu j).2
  · refine le_trans (s i).2 (h i _ _ (by simp [vary,corner]) ?_)
    intro j v
    have a : j ≠ i := fun e => v (by rw [e])
    simpa [vary,corner,v,a] using (hu j).1

/-- A two-colour rectangular test. It also handles disconnected windows. -/
theorem solve (hl : L ≤ H) (hc : ∀ i, Continuous (F i))
    (h : colorMono c F) (s : tests c L H F) :
    ∃ x : Path, (∀ i, x i ∈ Icc (L i) (H i)) ∧ ∀ i, F i x = 0 := by
  letI : ∀ i, Fact (L i ≤ H i) := fun i => ⟨hl i⟩
  let X := (i : ℕ) → Icc (L i) (H i)
  let v : X → Path := fun x i => (x i).1
  have box (x : X) (i : ℕ) : v x i ∈ Icc (L i) (H i) := (x i).2
  let R := fun (x : X) (i : ℕ) (t : ℝ) => F i (vary (v x) i t)
  have ct (x : X) (i : ℕ) : Continuous (R x i) := by
    apply (hc i).comp
    apply continuous_pi
    intro j
    by_cases e : j = i
    · simp only [vary,if_pos e]
      exact continuous_id'
    simp only [vary,if_neg e]
    exact continuous_const
  have ex (x : X) (i : ℕ) : ∃ t, IsGreatest (roots (L i) (H i) (R x i)) t :=
    highest (hl i) (ct x i) (faces h s _ (box x) i).1 (faces h s _ (box x) i).2
  let T : X → X := fun x i => ⟨(ex x i).choose,(ex x i).choose_spec.1.1⟩
  have ht : Antitone T := by
    intro x y le i
    refine AlternatingRoot.antitone (ex y i).choose_spec (ex x i).choose_spec
      ?_ (ct x i) (faces h s _ (box x) i).2
    intro t _
    apply h i _ _ (by simp [vary])
    intro j w
    have a : j ≠ i := fun e => w (by rw [e])
    simp only [vary,if_neg a]
    exact le j
  let S : X →o X := ⟨T ∘ T, ht.comp ht⟩
  let x := S.lfp
  let y := T x
  have hy : T y = x := S.map_lfp
  have z (u : X) (i : ℕ) : F i (vary (v u) i (v (T u) i)) = 0 :=
    (ex u i).choose_spec.1.2
  let a : Path := fun j => if c j then v x j else v y j
  refine ⟨a,fun j => ?_,?_⟩
  · unfold a
    split <;> exact box _ _
  intro i
  have same (w : Path) (hi : a i = w i) (hj : ∀ j, c j ≠ c i → a j = w j) :
      F i a = F i w := le_antisymm (h i _ _ hi (fun j e => (hj j e).le))
        (h i _ _ hi.symm (fun j e => (hj j e).ge))
  cases e : c i with
  | false =>
    apply Eq.trans _ (z x i)
    apply same _ (by simp [a,vary,e,y])
    intro j u
    have g : j ≠ i := fun w => u (by rw [w])
    have f : c j = true := by rw [e] at u; exact Bool.eq_true_of_not_eq_false u
    simp [a,vary,g,f]
  | true =>
    have j := z y i
    rw [hy] at j
    apply Eq.trans _ j
    apply same _ (by simp [a,vary,e])
    intro k u
    have g : k ≠ i := fun w => u (by rw [w])
    have f : c k = false := by rw [e] at u; exact Bool.eq_false_of_not_eq_true u
    simp [a,vary,g,f]

#print axioms faces
#print axioms solve
end
end Periodic.FaceColor
