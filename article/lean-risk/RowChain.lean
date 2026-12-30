import RowLens
namespace Periodic.RowChain
open RowLens
noncomputable section
set_option maxHeartbeats 2500000
variable {a b : ℝ} {n : ℕ} {r q u : ℕ → ℝ}

/-- Row indices are 0 through n. The incoming right moment q 0 is zero
at a free start and is allowed to range from -1/2 to 1/2 at a fixed start. -/
def rows (n : ℕ) (b : ℝ) (r q : ℕ → ℝ) : Prop :=
  |q 0| ≤ b ∧ ∀ j ≤ n, pair (r j-q j) (q (j+1))

def box (n : ℕ) (a b : ℝ) : Prop :=
  ∀ r : ℕ → ℝ, (∀ j ≤ n, |r j| ≤ a) → ∃ q, rows n b r q

def orbit (a b : ℝ) : ℕ → ℝ
  | 0 => a-b
  | j+1 => a+edge (orbit a b j)

theorem extend (hb : 0 ≤ b) (h0 : a-b ≤ u 0) (hu : ∀ j ≤ n, 0 ≤ u j)
    (step : ∀ j < n, u j ≤ 1/2 ∧ a+edge (u j) ≤ u (j+1))
    (hr : ∀ j ≤ n, |r j| ≤ a) :
    ∃ q : ℕ → ℝ, |q 0| ≤ b ∧ (∀ j < n, pair (r j-q j) (q (j+1))) ∧ |r n-q n| ≤ u n := by
  induction n with
  | zero =>
    obtain ⟨v,hv,e⟩ := start hb (show b ≤ u 0+b by linarith only [hu 0 le_rfl])
      ((hr 0 le_rfl).trans (show a ≤ u 0+b by linarith only [h0]))
    exact ⟨fun _ => v,hv,fun _ h => False.elim ((Nat.not_lt_zero _) h),by
      change |r 0-v| ≤ u 0
      linarith only [e]⟩
  | succ n ih =>
    obtain ⟨q,hq,k,m⟩ := ih (fun j h => hu j (by omega))
      (fun j h => step j (by omega)) (fun j h => hr j (by omega))
    obtain ⟨l,t⟩ := step n (by omega)
    obtain ⟨y,hy,w⟩ := nearest m l ((hr (n+1) le_rfl).trans
      (show a ≤ u (n+1)-edge (u n) by linarith only [t]))
      (by linarith only [hu (n+1) le_rfl])
    refine ⟨fun i => if i = n+1 then y else q i,by simpa using hq,?_,?_⟩
    · intro j hj
      dsimp
      rw [if_neg (by omega : j ≠ n+1)]
      by_cases e : j = n
      · subst j
        simpa using hy
      rw [if_neg (by omega : j+1 ≠ n+1)]
      exact k j (by omega)
    simp only [ite_true]
    linarith only [w]

theorem sufficient (hb : 0 ≤ b) (h0 : a-b ≤ u 0)
    (hu : ∀ j ≤ n, 0 ≤ u j ∧ u j ≤ 1/2)
    (step : ∀ j < n, a+edge (u j) ≤ u (j+1)) : box n a b := by
  intro r hr
  obtain ⟨q,hq,k,m⟩ := extend hb h0 (fun j h => (hu j h).1)
    (fun j h => ⟨(hu j (by omega)).2, step j h⟩) hr
  refine ⟨fun i => if i = n+1 then r n-q n else q i,by simpa using hq,?_⟩
  intro j hj
  dsimp
  rw [if_neg (by omega : j ≠ n+1)]
  by_cases e : j = n
  · subst j
    simpa using same (m.trans (hu n le_rfl).2)
  rw [if_neg (by omega : j+1 ≠ n+1)]
  exact k j (by omega)

theorem orient {x y s : ℝ} (h : pair x y) (hs : s=1 ∨ s= -1) :
    pair (s*x) (s*y) := by
  rcases hs with rfl|rfl
  · simpa using h
  simpa using turn h

theorem signs (j : ℕ) : (-1:ℝ)^j = 1 ∨ (-1:ℝ)^j = -1 := by
  induction j with
  | zero => simp
  | succ j ih => rcases ih with h|h <;> simp [pow_succ,h]

theorem alternating (h : rows n b (fun i => (-1)^i*a) q) (hu : ∀ j ≤ n, 0 ≤ orbit a b j)
    (j : ℕ) (hj : j ≤ n) : orbit a b j ≤ a-(-1)^j*q j := by
  induction j with
  | zero =>
    rw [orbit,pow_zero,one_mul]
    exact sub_le_sub_left (le_trans (le_abs_self _) h.1) _
  | succ j ih =>
    have k := ih (by omega)
    have p := orient (h.2 j (by omega)) (signs j)
    have f : (-1:ℝ)^j*((-1)^j*a-q j) = a-(-1)^j*q j := by
      rcases signs j with w|w <;> rw [w] <;> ring
    rw [f] at p
    have z := order (by linarith only [hu j (by omega)]) k (abs_le.mp (left p)).2
    rw [orbit,pow_succ]
    linarith only [z,least p]

theorem necessary (hb : 0 ≤ b) (h : box n a b) (hu : ∀ j ≤ n, 0 ≤ orbit a b j) :
    ∀ j ≤ n, orbit a b j ≤ 1/2 := by
  have hh := hu 0 (by omega)
  rw [orbit] at hh
  obtain ⟨q,hq⟩ := h (fun i => (-1)^i*a) (fun j _ => by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by linarith : 0 ≤ a)])
  intro j hj
  have p := orient (hq.2 j hj) (signs j)
  have f : (-1:ℝ)^j*((-1)^j*a-q j) = a-(-1)^j*q j := by
    rcases signs j with w|w <;> rw [w] <;> ring
  rw [f] at p
  exact (alternating hq hu j hj).trans (abs_le.mp (left p)).2

theorem criterion (hb : 0 ≤ b) (hu : ∀ j ≤ n, 0 ≤ orbit a b j) :
    box n a b ↔ ∀ j ≤ n, orbit a b j ≤ 1/2 := by
  refine ⟨fun h => necessary hb h hu,fun h => ?_⟩
  exact sufficient (u:=orbit a b) hb (by rw [orbit]) (fun j hj => ⟨hu j hj,h j hj⟩)
    (fun j _ => by rw [orbit])

#print axioms extend
#print axioms sufficient
#print axioms orient
#print axioms signs
#print axioms alternating
#print axioms necessary
#print axioms criterion
end
end Periodic.RowChain
