import ProfileCell
namespace Periodic.AlternatingRoot
noncomputable section
open Set
set_option maxHeartbeats 1800000

def eq (F : ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ → ℝ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => F t (x 1)
  | n+1 => fun t => G n (x n) t (x (n+2))

variable {l r : ℝ} {f g : ℝ → ℝ}
def roots (l r : ℝ) (f : ℝ → ℝ) := Icc l r ∩ {t | f t = 0}

theorem highest (hl : l ≤ r) (hf : Continuous f) (h₁ : f l ≤ 0) (h₂ : 0 ≤ f r) :
    ∃ t, IsGreatest (roots l r f) t := by
  have hc : IsCompact (roots l r f) := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hl hf.continuousOn
    (show (0:ℝ) ∈ Icc (f l) (f r) from ⟨h₁,h₂⟩)
  exact hc.exists_isGreatest ⟨t,ht,he⟩

theorem antitone {s t : ℝ} (hg : IsGreatest (roots l r g) s)
    (hf : IsGreatest (roots l r f) t) (h : ∀ u ∈ Icc l r, f u ≤ g u)
    (hc : Continuous f) (hr : 0 ≤ f r) : s ≤ t := by
  have hs : f s ≤ 0 := (h _ hg.1.1).trans_eq hg.1.2
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hg.1.1.2 hc.continuousOn
    (show (0:ℝ) ∈ Icc (f s) (f r) from ⟨hs,hr⟩)
  exact hu.1.trans (hf.2 (show u ∈ roots l r f from ⟨⟨hg.1.1.1.trans hu.1,hu.2⟩,he⟩))

/-- Raw one-site replacement reverses order. The square therefore has
a fixed point, and interleaving its two phases solves the half-line system. -/
theorem solve (L H : ℕ → ℝ) (F : ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hl : ∀ n, L n ≤ H n)
    (hc : ∀ x n, Continuous (eq F G x n))
    (hf : ∀ x : ℕ → ℝ, (∀ n, x n ∈ Icc (L n) (H n)) → ∀ n,
      eq F G x n (L n) ≤ 0 ∧ 0 ≤ eq F G x n (H n))
    (hm : ∀ x y : ℕ → ℝ, (∀ n, x n ∈ Icc (L n) (H n)) →
      (∀ n, y n ∈ Icc (L n) (H n)) → x ≤ y → ∀ n t, t ∈ Icc (L n) (H n) →
      eq F G x n t ≤ eq F G y n t) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ Icc (L n) (H n)) ∧ ∀ n, eq F G x n (x n) = 0 := by
  letI : ∀ n, Fact (L n ≤ H n) := fun n => ⟨hl n⟩
  let Box := (n : ℕ) → Icc (L n) (H n)
  let val : Box → ℕ → ℝ := fun x n => (x n).1
  have box (x : Box) (n : ℕ) : val x n ∈ Icc (L n) (H n) := (x n).2
  have exists_root (x : Box) (n : ℕ) :
      ∃ t, IsGreatest (roots (L n) (H n) (eq F G (val x) n)) t :=
    highest (hl n) (hc _ _) (hf _ (box x) n).1 (hf _ (box x) n).2
  let T : Box → Box := fun x n =>
    ⟨(exists_root x n).choose,(exists_root x n).choose_spec.1.1⟩
  have ht : Antitone T := by
    intro x y h n
    exact antitone (exists_root y n).choose_spec (exists_root x n).choose_spec
      (hm (val x) (val y) (box x) (box y) (fun j => h j) n) (hc _ _) (hf _ (box x) n).2
  let S : Box →o Box := ⟨T ∘ T, ht.comp ht⟩
  let x := S.lfp
  let y := T x
  have hy : T y = x := S.map_lfp
  have hT (u : Box) (n : ℕ) : eq F G (val u) n (val (T u) n) = 0 :=
    (exists_root u n).choose_spec.1.2
  have h₁ (n : ℕ) : eq F G (val y) n (val x n) = 0 := by
    simpa only [hy] using hT y n
  have h₂ (n : ℕ) : eq F G (val x) n (val y n) = 0 := hT x n
  let z := fun n => if Even n then val x n else val y n
  refine ⟨z,fun n => ?_,?_⟩
  · unfold z
    split
    · exact box _ _
    · exact box _ _
  intro n
  cases n with
  | zero => simpa [eq,z] using h₁ 0
  | succ m =>
    by_cases he : Even m
    · simpa [eq,z,Nat.even_add_one,he] using h₂ (m+1)
    · simpa [eq,z,Nat.even_add_one,he] using h₁ (m+1)

#print axioms highest
#print axioms antitone
#print axioms solve
end
end Periodic.AlternatingRoot
