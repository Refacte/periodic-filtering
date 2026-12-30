import InverseExtra
namespace Periodic.InverseResult
noncomputable section
open InverseRates InverseMass InverseSite InverseRatio InverseDepth InverseGroups InverseExtra
set_option maxHeartbeats 2300000

def Requested (w : List Block) (i : ℕ) : Prop :=
  ∃ a ∈ w, i = a.r+2 ∨ (a.pair = true ∧ i = a.r)

structure Layout (w : List Block) : Prop where
  even : ∀ a ∈ w, Even a.r
  start : ∀ a ∈ w, a.pair = true → 2 ≤ a.r
  after : ∀ p a l, w = p++a::l → ∀ t ∈ l, a.r+2 ≤ t.r
  prior : ∀ p a l, w = p++a::l → ∀ t ∈ p, t.r+2 ≤ a.r
  beforePair : ∀ p a l, w = p++a::l → a.pair = true → ∀ t ∈ p, t.r+4 ≤ a.r

def Cuts (w : List Block) : Prop :=
  ∀ p a l, w = p++a::l →
    2^47 * mass l a.r ≤ 2 * mass w a.r ∧ mass w (a.r+1) ≤ 2 * mass l (a.r+1)

structure Data (w : List Block) (D X : ℕ → ℝ) : Prop where
  support : Cuts w → ∀ i, 0 < D i →
    2 ≤ i ∧ Even i ∧ ∃ a ∈ w, a.r ≤ i ∧ i ≤ a.r+3
  jump : ∀ i, 2 ≤ i → Even i → 0 < D i → Jump w i
  front : ∀ i, Even i → q w i ≤ 1/2400 → X i ≤ 16*q w i
  localArc : ∀ i d L, 2 ≤ i → Even i → 8 ≤ d → 8 ≤ L → L ≤ 7*d →
    mass w (i-1) ≤ 4*2^L * mass w i →
    X (i-2)+D i ≤ bit d ^4/2^16 →
    ∃ Y e t x y : ℝ, Arc (X (i-2)+D i) Y e t x y (q w i) L

variable {w : List Block} {D X : ℕ → ℝ}

theorem probes (s : Layout w) : Cuts w := by
  intro p a l u
  rw [u]
  exact InverseMass.probes p l a (fun t h => by have := s.prior p a l u t h; omega)
    (fun t h => by have := s.after p a l u t h; omega)

theorem margin (v : Data w D X) {i d L : ℕ} (hi : 2 ≤ i) (he : Even i)
    (m : Moment w i d L) : bit (16*4^size w) < D i := by
  have a : Even (i-2) := by rw [Nat.even_iff] at he ⊢; omega
  have b := InverseDepth.depth m.large m.fast m.drop m.recover
    (v.front _ a) (v.localArc i d L hi he m.large m.slow m.fast m.length)
  exact lt_of_le_of_lt (anti (by have := upper w; have := m.cost; omega)) b

theorem includeSite (s : Layout w) (v : Data w D X) (i : ℕ)
    (h : Requested w i) : bit (16*4^size w) < D i := by
  obtain ⟨a,ha,g⟩ := h
  obtain ⟨p,l,u⟩ := List.append_of_mem ha
  have b := s.after p a l u
  have t := s.even a ha
  rcases g with e | ⟨f,e⟩
  · subst i
    apply margin v (by omega) (by rw [Nat.even_iff] at t ⊢; omega)
    rw [u]
    exact InverseGroups.last b (fun j hj => by have := s.prior p a l u j hj; omega)
  · subst i
    apply margin v (s.start a ha f) t
    rw [u]
    exact InverseGroups.pair b f (s.start a ha f) (s.beforePair p a l u f)

theorem support (s : Layout w) (v : Data w D X) (i : ℕ) (h : 0 < D i) :
    Requested w i := by
  obtain ⟨hi,he,a,ha,lo,up⟩ := v.support (probes s) i h
  have e := s.even a ha
  rcases (show i = a.r+2 ∨ i = a.r by rw [Nat.even_iff] at he e; omega) with j|j
  · exact ⟨a,ha,Or.inl j⟩
  subst i
  by_cases b : a.pair = true
  · exact ⟨a,ha,Or.inr ⟨b,rfl⟩⟩
  obtain ⟨p,l,u⟩ := List.append_of_mem ha
  by_contra g
  have z := v.jump _ hi he h
  rw [u] at z
  apply single (s.after p a l u) _ (by simpa using b) z
  intro t ht
  have h₁ : t ∈ w := by rw [u]; exact List.mem_append_left _ ht
  have h₂ : a.r ≠ t.r+2 := fun j => g ⟨t,h₁,Or.inl j⟩
  have h₃ := s.prior p a l u t ht
  have h₄ := s.even t h₁
  rw [Nat.even_iff] at h₄ e
  omega

theorem realize (s : Layout w) (v : Data w D X) {width : ℝ} (low : 0 ≤ width)
    (high : width ≤ bit (16*4^size w)) (i : ℕ) :
    width < D i ↔ Requested w i :=
  ⟨fun h => support s v i (low.trans_lt h),fun h => high.trans_lt (includeSite s v i h)⟩

#print axioms probes
#print axioms margin
#print axioms includeSite
#print axioms support
#print axioms realize
end
end Periodic.InverseResult
