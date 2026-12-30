import BiasMinimax
namespace Periodic.BiasUnique
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {p q t : ℝ} {a b c : ℕ → ℝ}
open BiasPrior BiasMinimax

/-- A posterior correction exists even if the prior has zeros. -/
theorem posterior (hp : 0 < p) (hq : 0 < q) (ha : law n a) :
    ∃ c, c 0 = 0 ∧ c (n+1) = 1 ∧ balance n p q a c := by
  let c : ℕ → ℝ
    | 0 => 0
    | j+1 => if j = n then 1 else a j*p/(a j*p + a (j+1)*q)
  refine ⟨c,rfl,by simp [c],?_⟩
  intro j hj
  simp only [c, if_neg hj.ne]
  have hl := mul_nonneg (ha.1 j hj.le) hp.le
  have hr := mul_nonneg (ha.1 (j+1) hj) hq.le
  by_cases h : a j*p + a (j+1)*q = 0
  · rw [h,div_zero,mul_zero,sub_zero,mul_one]
    linarith only [h,hl,hr]
  · field_simp
    ring

theorem forced (hp : 0 < p) (hq : 0 < q) (ha : law n a)
    (hl : BayesFloor n p q t a) (hr : ∀ j ≤ n, risk p q b j = t) :
    balance n p q a b := by
  obtain ⟨c,h0,hn,hc⟩ := posterior hp hq ha
  have he := excess h0 hn hc b
  rw [average_equal ha hr] at he
  have hgn : ∀ j ∈ range (n+1), 0 ≤ a j * gap p q c b j := by
    intro j hj
    apply mul_nonneg (ha.1 j (Nat.le_of_lt_succ (mem_range.mp hj)))
    unfold gap
    positivity
  have hz : avg n a (gap p q c b) = 0 :=
    le_antisymm (by linarith only [he,hl c]) (sum_nonneg hgn)
  have edge (j : ℕ) (hj : j ≤ n) :
      a j = 0 ∨ (b j = c j ∧ b (j+1) = c (j+1)) := by
    have z := (sum_eq_zero_iff_of_nonneg hgn).mp hz j (mem_range.mpr (Nat.lt_succ_of_le hj))
    rcases mul_eq_zero.mp z with h|g
    · exact Or.inl h
    right
    unfold gap at g
    constructor
    · by_contra hne
      have h1 := mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      exact (add_pos_of_pos_of_nonneg h1 (mul_nonneg hp.le (sq_nonneg _))).ne' g
    · by_contra hne
      have h1 := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      exact (add_pos_of_nonneg_of_pos (mul_nonneg hq.le (sq_nonneg _)) h1).ne' g
  intro j hj
  have hm := hc j hj
  rcases edge j hj.le with h|h
  · rcases edge (j+1) hj with g|g
    · simp [h,g]
    · rw [g.1]
      exact hm
  · rw [h.2]
    exact hm

theorem same (hq : 0 < q) (hi : inside n b)
    (ha : law n a) (ha' : balance n p q a b)
    (hc : law n c) (hc' : balance n p q c b) (hw : 0 < a 0) :
    ∀ j ≤ n, c j = a j := by
  have cross : ∀ j ≤ n, c j * a 0 = a j * c 0 := by
    intro j hj
    induction j with
    | zero => ring
    | succ j ih =>
      have hb := (hi j hj).1
      apply mul_right_cancel₀ (mul_pos hq hb).ne'
      calc
        _ = c (j+1)*q*b (j+1)*a 0 := by ring
        _ = c j*a 0*p*(1-b (j+1)) := by rw [hc' j hj]; ring
        _ = a j*p*(1-b (j+1))*c 0 := by rw [ih (by omega)]; ring
        _ = _ := by rw [← ha' j hj]; ring
  have base : a 0 = c 0 := by
    have e := sum_congr (s₁:=range (n+1)) rfl (fun j hj =>
      cross j (Nat.le_of_lt_succ (mem_range.mp hj)))
    rw [← sum_mul,← sum_mul,ha.2,hc.2,one_mul,one_mul] at e
    exact e
  intro j hj
  apply mul_right_cancel₀ hw.ne'
  exact (cross j hj).trans (by rw [base])

theorem unique_prior (hp : 0 < p) (hq : 0 < q) (hi : inside n b)
    (h0 : b 0 = 0) (hn : b (n+1) = 1) (hr : ∀ j ≤ n, risk p q b j = t) :
    ∃ a, law n a ∧ (∀ j ≤ n, 0 < a j) ∧ balance n p q a b ∧ BayesFloor n p q t a ∧
      ∀ c, law n c → BayesFloor n p q t c → ∀ j ≤ n, c j = a j := by
  obtain ⟨a,ha,hw,h,hl⟩ := (certificate hp hq hi h0 hn hr).2.2
  exact ⟨a,ha,hw,h,hl,fun _ hc hf =>
    same hq hi ha h hc (forced hp hq hc hf hr) (hw 0 (Nat.zero_le _))⟩

#print axioms posterior
#print axioms forced
#print axioms same
#print axioms unique_prior
end
end Periodic.BiasUnique
