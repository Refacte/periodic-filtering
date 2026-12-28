import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Filter128.Cover

def hit (r y : ℝ) (xs : List ℝ) : Prop := ∃ a ∈ xs, a ≤ y ∧ y ≤ r*a

def RealCover (r k z : ℝ) (xs : List ℝ) : Prop :=
  ∀ y : ℝ, k ≤ y → y < z → hit r y xs

def IntCover (r : ℝ) (k : ℕ) (z : ℝ) (xs : List ℝ) : Prop :=
  ∀ y : ℕ, k ≤ y → (y:ℝ) < z → hit r y xs

variable {r k z a y : ℝ} {xs : List ℝ}

theorem farther (hr : 1 < r) (ha : a ≤ k) (hy : r*k < y)
    (h : hit r y xs) : hit r y (xs.erase a) := by
  obtain ⟨b,hb,h1,h2⟩ := h
  have hba : b ≠ a := by
    intro he
    subst b
    exact hy.not_ge (h2.trans (mul_le_mul_of_nonneg_left ha (by linarith)))
  exact ⟨b,(List.mem_erase_of_ne hba).mpr hb,h1,h2⟩

theorem real_cover (hr : 1 < r) (hk : 0 < k) (z : ℝ) (n : ℕ) :
    (∃ xs : List ℝ, xs.length ≤ n ∧ RealCover r k z xs) ↔ z ≤ r^n*k := by
  have hrp : 0 < r := by linarith
  induction n generalizing k with
  | zero =>
    rw [pow_zero,one_mul]
    constructor
    · rintro ⟨xs,hs,h⟩
      by_contra! hlt
      obtain ⟨a,ha,_⟩ := h k le_rfl hlt
      have : xs = [] := by simpa using hs
      simp [this] at ha
    · intro h
      exact ⟨[],le_rfl,fun _ h1 h2 => False.elim (h2.not_ge (h.trans h1))⟩
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    constructor
    · rintro ⟨xs,hs,h⟩
      by_contra! hlt
      have hpow : 0 < r^n := pow_pos hrp _
      have h0 : k < z := by
        have h1 : k ≤ r*k := le_mul_of_one_le_left hk.le hr.le
        exact lt_of_le_of_lt (h1.trans (le_mul_of_one_le_left (mul_pos hrp hk).le
          (one_le_pow₀ hr.le))) hlt
      obtain ⟨a,ha,hak,_⟩ := h k le_rfl h0
      obtain ⟨b,hb,hb'⟩ := exists_between ((lt_div_iff₀' hpow).mpr hlt)
      have hbk : k < b := lt_of_le_of_lt (le_mul_of_one_le_left hk.le hr.le) hb
      have hc : RealCover r b z (xs.erase a) := by
        intro y hy hy'
        exact farther hr hak (hb.trans_le hy) (h y (hbk.le.trans hy) hy')
      have hlen : (xs.erase a).length ≤ n := by
        rw [List.length_erase_of_mem ha]
        omega
      exact ((lt_div_iff₀' hpow).mp hb').not_ge ((ih (hk.trans hbk)).mp ⟨_,hlen,hc⟩)
    · intro h
      obtain ⟨xs,hs,hc⟩ := (ih (mul_pos hrp hk)).mpr h
      refine ⟨k::xs, by simpa using hs, ?_⟩
      intro y h1 h2
      rcases le_total y (r*k) with h3|h3
      · exact ⟨k,by simp,h1,h3⟩
      · obtain ⟨b,hb,h4,h5⟩ := hc y h3 h2
        exact ⟨b,List.mem_cons_of_mem _ hb,h4,h5⟩

theorem count (hr : 1 < r) (hk : 0 < k) (hz : 0 < z) (n : ℕ) :
    (∃ xs : List ℝ, xs.length ≤ n ∧ RealCover r k z xs) ↔
    ⌈Real.log (z/k) / Real.log r⌉₊ ≤ n := by
  have hrp : 0 < r := by linarith
  rw [real_cover hr hk,Nat.ceil_le,div_le_iff₀ (Real.log_pos hr),
    ← Real.log_pow,Real.log_le_log_iff (div_pos hz hk) (pow_pos hrp _),div_le_iff₀ hk]

noncomputable def step (r : ℝ) (j : ℕ) := ⌊r*j⌋₊+1
noncomputable def reach (r : ℝ) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | m+1 => reach r (step r j) m

theorem integer_cover (hr : 1 < r) (j : ℕ) (hj : 0 < j) (z : ℝ) (n : ℕ) :
    (∃ xs : List ℝ, xs.length ≤ n ∧ IntCover r j z xs) ↔ z ≤ (reach r j n : ℝ) := by
  have hrp : 0 < r := by linarith
  induction n generalizing j with
  | zero =>
    rw [reach]
    constructor
    · rintro ⟨xs,hs,h⟩
      by_contra! hlt
      obtain ⟨a,ha,_⟩ := h j le_rfl hlt
      have : xs = [] := by simpa using hs
      simp [this] at ha
    · intro h
      exact ⟨[],le_rfl,fun _ h1 h2 => False.elim (h2.not_ge (h.trans (by exact_mod_cast h1)))⟩
  | succ n ih =>
    have hnext : r*j < (step r j : ℝ) := by
      rw [step,Nat.cast_add_one]
      exact Nat.lt_floor_add_one _
    have hmore : j < step r j := by
      have h : (j:ℝ) < (step r j : ℝ) :=
        lt_of_le_of_lt (le_mul_of_one_le_left (Nat.cast_nonneg _) hr.le) hnext
      exact_mod_cast h
    rw [reach]
    refine Iff.trans ?_ (ih (step r j) (hj.trans hmore))
    constructor
    · rintro ⟨xs,hs,h⟩
      by_cases h0 : (j:ℝ) < z
      · obtain ⟨a,ha,hak,_⟩ := h j le_rfl h0
        refine ⟨xs.erase a, ?_, ?_⟩
        · rw [List.length_erase_of_mem ha]
          omega
        · intro i hi hi'
          exact farther hr hak (hnext.trans_le (by exact_mod_cast hi))
            (h i (hmore.le.trans hi) hi')
      · refine ⟨[],Nat.zero_le _,?_⟩
        intro i hi hi'
        exact False.elim (h0 (lt_of_le_of_lt (by exact_mod_cast hmore.le.trans hi) hi'))
    · rintro ⟨xs,hs,h⟩
      refine ⟨(j:ℝ)::xs,by simpa using hs,?_⟩
      intro i hi hi'
      by_cases hm : step r j ≤ i
      · obtain ⟨b,hb,h1,h2⟩ := h i hm hi'
        exact ⟨b,List.mem_cons_of_mem _ hb,h1,h2⟩
      · have hfl : i ≤ ⌊r*(j:ℝ)⌋₊ := by unfold step at hm; omega
        exact ⟨j,by simp,by exact_mod_cast hi,le_trans (by exact_mod_cast hfl)
          (Nat.floor_le (mul_nonneg hrp.le (Nat.cast_nonneg _)))⟩

#print axioms farther
#print axioms real_cover
#print axioms count
#print axioms integer_cover
end Filter128.Cover
