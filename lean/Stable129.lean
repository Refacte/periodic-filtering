import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter129.Stable
noncomputable def size (a : ℕ → ℝ) : ℝ := Real.sqrt (∑' i, (a i)^2)
def finite (a : ℕ → ℝ) := Summable fun i => (a i)^2
variable {a b d : ℕ → ℝ} {H : ℝ → ℝ}
noncomputable def trace (H : ℝ → ℝ) (a : ℕ → ℝ) (i : ℕ) : ℝ := H (1+a i)

theorem pos (a : ℕ → ℝ) : 0 ≤ size a := Real.sqrt_nonneg _

theorem energy (a : ℕ → ℝ) : (size a)^2 = ∑' i, (a i)^2 :=
  Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)

theorem atom (ha : finite a) (i : ℕ) : |a i| ≤ size a := by
  have h : (a i)^2 ≤ ∑' j, (a j)^2 := Summable.le_tsum ha i (fun _ _ => sq_nonneg _)
  nlinarith [sq_abs (a i), energy a, pos a]

theorem dom (ha : finite a) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, |b i| ≤ c*|a i|) : finite b ∧ size b ≤ c*size a := by
  have hh : ∀ i, (b i)^2 ≤ c^2*(a i)^2 := by
    intro i
    simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have ht := Summable.mul_left (c^2) ha
  have hb := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hh ht
  have he := hb.tsum_le_tsum hh ht
  rw [tsum_mul_left, ← energy, ← energy, ← mul_pow] at he
  exact ⟨hb,by nlinarith [mul_nonneg hc (pos a)]⟩

theorem triangle (ha : finite a) (hb : finite b) (hd : finite d)
    (h : ∀ i, a i = b i + d i) : size a ≤ size b + size d := by
  rcases (pos b).eq_or_lt with h0|h0
  · have e : a = d := by
      funext i
      have hi := atom hb i
      rw [← h0,abs_nonpos_iff] at hi
      simpa only [hi, zero_add] using h i
    rw [← h0, zero_add, e]
  rcases (pos d).eq_or_lt with h1|h1
  · have e : a = b := by
      funext i
      have hi := atom hd i
      rw [← h1,abs_nonpos_iff] at hi
      simpa only [hi, add_zero] using h i
    rw [← h1, add_zero, e]
  let B := size b
  let D := size d
  have hi : ∀ i, B*D*(a i)^2 ≤ D*(B+D)*(b i)^2+B*(B+D)*(d i)^2 := by
    intro i
    rw [h i]
    nlinarith [sq_nonneg (D*b i-B*d i)]
  have hx := Summable.mul_left (B*D) ha
  have hy := Summable.mul_left (D*(B+D)) hb
  have hz := Summable.mul_left (B*(B+D)) hd
  have he := hx.tsum_le_tsum hi (hy.add hz)
  rw [hy.tsum_add hz,tsum_mul_left,tsum_mul_left,tsum_mul_left,← energy,← energy,← energy] at he
  have hs : (size a)^2 ≤ (B+D)^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos h0 h1)
    change B*D*(size a)^2 ≤ B*D*(B+D)^2
    change B*D*(size a)^2 ≤ D*(B+D)*B^2+B*(B+D)*D^2 at he
    linarith only [he]
  change (size a)^2 ≤ (size b+size d)^2 at hs
  nlinarith [pos a,pos b,pos d]

variable {A t η ξ : ℝ}
def ok (H : ℝ → ℝ) (A : ℝ) :=
  H 1 = 0 ∧ ∀ x y : ℝ, |x| ≤ A → |y| ≤ A → |H (1+x)-H (1+y)| ≤ |x-y|

theorem control (ha : finite a) (hA : size a ≤ A) (hp : ok H A) :
    finite (trace H a) ∧ size (trace H a) ≤ size a := by
  have hh : ∀ i, |trace H a i| ≤ 1 * |a i| := by
    intro i
    have h := hp.2 (a i) 0 ((atom ha i).trans hA) (by simpa using (pos a).trans hA)
    simpa [trace,hp.1] using h
  simpa using dom ha zero_le_one hh

theorem oneSide (ha : finite a) (hb : finite b) (hd : finite d)
    (hA : size a ≤ A) (hB : size b ≤ A) (hp : ok H A)
    (h : ∀ i, |a i-b i| ≤ |d i|) :
    size (trace H a) ≤ size (trace H b) + size d := by
  let e : ℕ → ℝ := fun i => trace H a i - trace H b i
  have he : ∀ i, |e i| ≤ 1 * |d i| := by
    intro i
    rw [one_mul]
    exact (hp.2 _ _ ((atom ha i).trans hA) ((atom hb i).trans hB)).trans (h i)
  obtain ⟨het,hes⟩ := dom hd zero_le_one he
  rw [one_mul] at hes
  apply le_trans _ (add_le_add_right hes _)
  exact triangle (control ha hA hp).1 (control hb hB hp).1 het (by intro i; dsimp [e]; ring)

theorem stable (ha : finite a) (hb : finite b) (hd : finite (fun i => a i-b i))
    (hA : size a ≤ A) (hB : size b ≤ A) (hp : ok H A) :
    |size (trace H a)-size (trace H b)| ≤ size (fun i => a i-b i) := by
  have hu := oneSide ha hb hd hA hB hp (fun _ => le_rfl)
  have hl := oneSide hb ha hd hB hA hp (fun i => (abs_sub_comm _ _).le)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem certify (ha : finite a) (hA : size a ≤ A) (hp : ok H A)
    (hm : ∀ x, |x| ≤ A → t-(1+x) ≤ H (1+x)+η) (i : ℕ) :
    t-η-size (trace H a) ≤ 1+a i := by
  have he := atom (control ha hA hp).1 i
  change |H (1+a i)| ≤ size (trace H a) at he
  linarith [(abs_le.mp he).2,hm (a i) ((atom ha i).trans hA)]

theorem rate (ha : finite a) (hA : size a ≤ A) (ht : t < 1) (hη : η ≤ ξ) (hξ : 0 ≤ ξ)
    (hp : ∀ x, |x| ≤ A → t ≤ 1+x → |H (1+x)| ≤ ξ/(1-t)*|x|)
    (h : ∀ i, t ≤ 1+a i) :
    t-ξ*(1+A/(1-t)) ≤ t-η-size (trace H a) := by
  have hc := div_nonneg hξ (sub_nonneg.mpr ht.le)
  have hh : ∀ i, |trace H a i| ≤ ξ/(1-t)*|a i| :=
    fun i => hp _ ((atom ha i).trans hA) (h i)
  have he := (dom ha hc hh).2.trans (mul_le_mul_of_nonneg_left hA hc)
  rw [show ξ/(1-t)*A = ξ*(A/(1-t)) by ring] at he
  linarith

#print axioms pos
#print axioms energy
#print axioms atom
#print axioms dom
#print axioms triangle
#print axioms control
#print axioms oneSide
#print axioms stable
#print axioms certify
#print axioms rate
end Filter129.Stable
