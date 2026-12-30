import FiniteDual

namespace Periodic.Extend
noncomputable section
open Glue Filter
set_option maxHeartbeats 1300000

variable {f : ℝ → ℝ} {N : ℕ} {D c : ℝ}

/-- Rotate a graph by half a turn around a zero on the horizontal axis. -/
def reflected (c : ℝ) (f : ℝ → ℝ) (x : ℝ) := -f (2*c-x)

theorem reflected_deriv (hf : Differentiable ℝ f) (c x : ℝ) :
    HasDerivAt (reflected c f) (deriv f (2*c-x)) x := by
  simpa [reflected, Function.comp_def] using
    ((hf (2*c-x)).hasDerivAt.comp x ((hasDerivAt_id' x).const_sub (2*c))).neg

def step (c : ℝ) (f : ℝ → ℝ) := splice c f (reflected c f)

theorem advance (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f))
    (he : f c = 0) (hp : f (c-1) = 0) :
    Differentiable ℝ (step c f) ∧ LipschitzWith 1 (deriv (step c f)) ∧
      step c f (c+1) = 0 ∧ step c f c = 0 := by
  have h₀ : f c = reflected c f c := by
    rw [reflected,show 2*c-c=c by ring,he,neg_zero]
  have h₁ : deriv f c = deriv (reflected c f) c := by
    rw [(reflected_deriv hf c c).deriv,show 2*c-c=c by ring]
  have hg : Differentiable ℝ (reflected c f) :=
    fun x => (reflected_deriv hf c x).differentiableAt
  have hg' : LipschitzWith 1 (deriv (reflected c f)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [(reflected_deriv hf c x).deriv,(reflected_deriv hf c y).deriv]
    have a := hl.dist_le_mul (2*c-x) (2*c-y)
    rw [Real.dist_eq (2*c-x),show 2*c-x-(2*c-y)=y-x by ring,abs_sub_comm] at a
    rwa [Real.dist_eq x]
  have hd := match_deriv hf hg h₀ h₁
  have eq : deriv (step c f) = splice c (deriv f) (deriv (reflected c f)) :=
    funext fun t => (hd t).deriv
  refine ⟨fun x => (hd x).differentiableAt,eq.symm ▸ join_lip hl hg' h₁,?_,?_⟩
  · rw [step,last h₀ _ (by linarith),reflected,show 2*c-(c+1)=c-1 by ring,hp,neg_zero]
  · rw [step,first _ le_rfl,he]

def stage (f : ℝ → ℝ) (N : ℕ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => step ((N+n : ℕ):ℝ) (stage f N n)

theorem persists {n m : ℕ} (h : n ≤ m) {x : ℝ} (hx : x ≤ ((N+n : ℕ):ℝ)) :
    stage f N m x = stage f N n x := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have h' : x ≤ ((N+m : ℕ):ℝ) := hx.trans (by exact_mod_cast Nat.add_le_add_left hm N)
    rw [stage,step,first _ h',ih]

theorem stages (hn : 1 ≤ N) (hf : FiniteDual.feasible N D f)
    (he : f N = 0) (hp : f ((↑(N-1:ℕ)):ℝ) = 0) (n : ℕ) :
    Differentiable ℝ (stage f N n) ∧ LipschitzWith 1 (deriv (stage f N n)) ∧
      stage f N n ((N+n:ℕ):ℝ) = 0 ∧ stage f N n (((N+n:ℕ):ℝ)-1) = 0 := by
  induction n with
  | zero =>
    rw [Nat.cast_sub hn,Nat.cast_one] at hp
    exact ⟨hf.1,hf.2.1,he,hp⟩
  | succ n ih =>
    rw [stage,← Nat.add_assoc,Nat.cast_add (N+n) 1,Nat.cast_one,add_sub_cancel_right]
    exact advance ih.1 ih.2.1 ih.2.2.1 ih.2.2.2

def index (x : ℝ) : ℕ := Classical.choose (exists_nat_gt x)

theorem covered (N : ℕ) (x : ℝ) : x < ((N+index x:ℕ):ℝ) := by
  have e : x < (index x:ℝ) := Classical.choose_spec (exists_nat_gt x)
  exact e.trans_le (by exact_mod_cast Nat.le_add_left (index x) N)

def prolong (f : ℝ → ℝ) (N : ℕ) (x : ℝ) := stage f N (index x) x

theorem agrees (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ≤ ((N+n:ℕ):ℝ)) :
    prolong f N x = stage f N n x := by
  rcases le_total n (index x) with h|h
  · exact persists h hx
  · exact (persists h (covered N x).le).symm

/-- Stabilization on a left half-line gives exact local agreement at any interior
point of that half-line. A common stage handles both points of a Lipschitz test. -/
theorem extend (hn : 1 ≤ N) (hf : FiniteDual.feasible N D f)
    (he : f N = 0) (hp : f ((↑(N-1:ℕ)):ℝ) = 0) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith 1 (deriv g) ∧
      (∀ j : ℕ, -D ≤ g j ∧ g j ≤ 0) ∧
      (∀ x ∈ Set.Icc (0:ℝ) N, g x = f x) ∧ (∀ j : ℕ, N ≤ j → g j = 0) := by
  have h := stages hn hf he hp
  have hd (n : ℕ) (x : ℝ) (hx : x < ((N+n:ℕ):ℝ)) :
      HasDerivAt (prolong f N) (deriv (stage f N n) x) x := by
    apply ((h n).1 x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact agrees f n (le_of_lt hy)
  have eq (x : ℝ) (hx : x ≤ N) : prolong f N x = f x := agrees (N := N) f 0 hx
  have z (j : ℕ) (hj : N ≤ j) : prolong f N j = 0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [agrees f n le_rfl]
    exact (h n).2.2.1
  refine ⟨prolong f N,fun x => (hd _ x (covered N x)).differentiableAt,?_,?_,
    fun x hx => eq x hx.2,z⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hm := covered N (max x y)
    rw [(hd _ x ((le_max_left x y).trans_lt hm)).deriv,
      (hd _ y ((le_max_right x y).trans_lt hm)).deriv]
    exact (h _).2.1.dist_le_mul x y
  · intro j
    rcases le_total j N with hj|hj
    · rw [eq j (by exact_mod_cast hj)]
      exact hf.2.2 j hj
    · rw [z j hj]
      simpa only [he] using hf.2.2 N le_rfl

#print axioms reflected_deriv
#print axioms advance
#print axioms persists
#print axioms stages
#print axioms covered
#print axioms agrees
#print axioms extend
end
end Periodic.Extend
