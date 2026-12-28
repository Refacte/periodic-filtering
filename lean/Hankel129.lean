import Mathlib.Topology.Order.Monotone
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Polynomial Filter
open scoped BigOperators
/- Two Hankel tests for a real square-summable sequence.

The proof uses no minimizer. For a root z with nonpositive real part,
remove (X-z) while multiplying the energy of the quotient by |z|².
The cost difference is the nonnegative second moment minus twice Re z
times the shifted form. For a polynomial with no such root, evaluation
at every nonpositive real point dominates evaluation at zero in modulus.
For the converse negative test, geometric powers separate a negative
atom from the entire nonnegative support. The matrix decision theorem states both
equivalences with Mathlib's matrix positive semidefiniteness predicate. -/
namespace Filter129.Hankel

noncomputable section
variable {a : ℕ → ℝ}

def moment (a : ℕ → ℝ) (k : ℕ) : ℝ := ∑' i, (a i)^2 * (1+a i)^k

def poly (d : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range d, b i * x^i

def form (a : ℕ → ℝ) (d k : ℕ) (b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, b i * b j * moment a (i+j+k)

def localizes (a : ℕ → ℝ) (d : ℕ) : Prop := ∀ b, 0 ≤ form a d 1 b

def subtractedFails (a : ℕ → ℝ) (d : ℕ) : Prop :=
  ∃ b, form a (d+1) 0 b < (b 0)^2

def charge (a : ℕ → ℝ) (k : ℕ) (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (a i)^2 * (1+a i)^k * (f (1+a i))^2

theorem bounded (hs : Summable fun i => (a i)^2) (i : ℕ) :
    |1+a i| ≤ 2+∑' j, (a j)^2 := by
  have hb := hs.le_tsum i (fun _ _ => sq_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (a i-1/2),sq_nonneg (a i+1/2)]

theorem monomial (hs : Summable fun i => (a i)^2) (k : ℕ) :
    Summable fun i => (a i)^2 * (1+a i)^k := by
  apply Summable.of_norm_bounded (hs.mul_right ((2+∑' j, (a j)^2)^k))
  intro i
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (bounded hs i) k)
    (sq_nonneg _)

theorem expansion (d k : ℕ) (b : ℕ → ℝ) (i : ℕ) :
    charge a k (poly d b) i =
      ∑ u ∈ Finset.range d, ∑ v ∈ Finset.range d,
        b u * b v * ((a i)^2 * (1+a i)^(u+v+k)) := by
  unfold charge poly
  rw [sq (∑ u ∈ Finset.range d, b u * (1+a i)^u), Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [pow_add,pow_add]
  ring

theorem gram (hs : Summable fun i => (a i)^2) (d k : ℕ) (b : ℕ → ℝ) :
    Summable (charge a k (poly d b)) ∧
      (∑' i, charge a k (poly d b) i) = form a d k b := by
  let t := fun (u v i : ℕ) => b u * b v * ((a i)^2 * (1+a i)^(u+v+k))
  have h1 : ∀ u v, Summable (t u v) := fun u v =>
    (monomial hs _).mul_left (b u*b v)
  have h2 : ∀ u, Summable fun i => ∑ v ∈ Finset.range d, t u v i := by
    intro u
    exact summable_sum (fun v _ => h1 u v)
  rw [show charge a k (poly d b) =
      (fun i => ∑ u ∈ Finset.range d, ∑ v ∈ Finset.range d, t u v i) from
      funext (expansion d k b)]
  refine ⟨summable_sum (fun u _ => h2 u), ?_⟩
  rw [Summable.tsum_finsetSum (fun u (_ : u ∈ Finset.range d) => h2 u)]
  apply Finset.sum_congr rfl
  intro u _
  rw [Summable.tsum_finsetSum (fun v (_ : v ∈ Finset.range d) => h1 u v)]
  apply Finset.sum_congr rfl
  intro v _
  exact tsum_mul_left

theorem eval_zero (b : ℕ → ℝ) (d : ℕ) : poly (d+1) b 0 = b 0 := by
  unfold poly
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ h
    simp [zero_pow h]
  · simp

def value (p : ℂ[X]) (x : ℝ) : ℝ := Complex.normSq (p.eval (x:ℂ))
def cost (a : ℕ → ℝ) (k : ℕ) (p : ℂ[X]) (i : ℕ) : ℝ :=
  (a i)^2 * (1+a i)^k * value p (1+a i)

theorem cost_sum {p : ℂ[X]} {d : ℕ} (hp : p.natDegree < d) (k : ℕ) (i : ℕ) :
    cost a k p i =
      charge a k (poly d (fun j => (p.coeff j).re)) i +
      charge a k (poly d (fun j => (p.coeff j).im)) i := by
  unfold cost value charge poly
  rw [Complex.normSq_apply, Polynomial.eval_eq_sum_range' hp,Complex.re_sum,Complex.im_sum]
  simp_rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  ring

theorem complex_gram (hs : Summable fun i => (a i)^2)
    {p : ℂ[X]} {d : ℕ} (hp : p.natDegree < d) (k : ℕ) :
    Summable (cost a k p) ∧
    (∑' i, cost a k p i) =
      form a d k (fun j => (p.coeff j).re) + form a d k (fun j => (p.coeff j).im) := by
  rw [show cost a k p = (fun i =>
      charge a k (poly d (fun j => (p.coeff j).re)) i +
      charge a k (poly d (fun j => (p.coeff j).im)) i) from funext (cost_sum hp k)]
  obtain ⟨hr,h1⟩ := gram hs d k (fun j => (p.coeff j).re)
  obtain ⟨hi,h2⟩ := gram hs d k (fun j => (p.coeff j).im)
  exact ⟨hr.add hi, by rw [hr.tsum_add hi, h1, h2]⟩

theorem cost_summable (hs : Summable fun i => (a i)^2) (k : ℕ) (p : ℂ[X]) :
    Summable (cost a k p) := (complex_gram hs (Nat.lt_succ_self _) k).1

theorem discard (hs : Summable fun i => (a i)^2)
    {p : ℂ[X]} {d : ℕ} (hp : p.natDegree < d) (hl : localizes a d)
    (z : ℂ) (hz : z.re ≤ 0) :
    Complex.normSq z * (∑' i, cost a 0 p i) ≤
       ∑' i, cost a 0 ((X-C z)*p) i := by
  have h1 : 0 ≤ ∑' i, cost a 1 p i := by
    rw [(complex_gram hs hp 1).2]
    exact add_nonneg (hl _) (hl _)
  have h2 : 0 ≤ ∑' i, cost a 2 p i := by
    apply tsum_nonneg
    intro i
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Complex.normSq_nonneg _)
  have he : ∀ i, cost a 0 ((X-C z)*p) i = cost a 2 p i -
      (2*z.re)*cost a 1 p i + Complex.normSq z * cost a 0 p i := by
    intro i
    unfold cost value
    rw [eval_mul, eval_sub,eval_X,eval_C,map_mul]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  simp_rw [he]
  have h0 := cost_summable hs 0 p
  have h1' := (cost_summable hs 1 p).mul_left (2*z.re)
  have h2' := cost_summable hs 2 p
  rw [(h2'.sub h1').tsum_add (h0.mul_left _), h2'.tsum_sub h1',tsum_mul_left,tsum_mul_left]
  exact le_add_of_nonneg_left (sub_nonneg.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (by linarith) h1).trans h2))

theorem product_at_left {x : ℝ} (hx : x ≤ 0) (s : Multiset ℂ)
    (h : ∀ z ∈ s, 0 ≤ z.re) :
    value ((s.map (fun z => X - C z)).prod) 0 ≤
    value ((s.map (fun z => X - C z)).prod) x := by
  induction s using Multiset.induction_on with
  | empty => simp [value]
  | @cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ht := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    have hz' : Complex.normSq ((0:ℂ)-z) ≤ Complex.normSq ((x:ℂ)-z) := by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.zero_re,
        Complex.zero_im,Complex.ofReal_re,Complex.ofReal_im]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hz]
    simp only [value,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C,
      Complex.ofReal_zero,map_mul]
    exact mul_le_mul hz' ht (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem right_roots {x : ℝ} (hx : x ≤ 0) (p : ℂ[X])
    (h : ∀ z ∈ p.roots, 0 ≤ z.re) : value p 0 ≤ value p x := by
  have ht := product_at_left hx p.roots h
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  simp only [value,eval_mul,eval_C,map_mul]
  exact mul_le_mul_of_nonneg_left ht (Complex.normSq_nonneg _)

/-- A positive semidefinite shifted form propagates evaluation domination
from any point on the closed negative ray to the origin. -/
theorem propagate (hs : Summable fun i => (a i)^2)
    {d : ℕ} (hl : localizes a d) {x : ℝ} (hx : x ≤ 0)
    (control : ∀ q : ℂ[X], q.natDegree ≤ d → value q x ≤ ∑' i, cost a 0 q i)
    (p : ℂ[X]) (hd : p.natDegree ≤ d) :
    value p 0 ≤ ∑' i, cost a 0 p i := by
  suffices aux : ∀ n : ℕ, ∀ q : ℂ[X], q.natDegree = n → n ≤ d →
      value q 0 ≤ ∑' i, cost a 0 q i from aux _ p rfl hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq hnd
    by_cases hr : ∀ z ∈ q.roots, 0 ≤ z.re
    · apply (right_roots hx q hr).trans
      exact control q (hq.le.trans hnd)
    push Not at hr
    obtain ⟨z,hz,hneg⟩ := hr
    have hq0 : q ≠ 0 := by
      intro h
      simp [h] at hz
    obtain ⟨r,rfl⟩ := dvd_iff_isRoot.mpr ((mem_roots hq0).mp hz)
    have hr0 : r ≠ 0 := right_ne_zero_of_mul hq0
    rw [natDegree_mul (X_sub_C_ne_zero _) hr0,natDegree_X_sub_C] at hq
    have hrd : r.natDegree < d := by omega
    have hr' := ih r.natDegree (by omega) r rfl hrd.le
    rw [show value ((X-C z)*r) 0 = Complex.normSq z * value r 0 by
      simp [value]]
    exact (mul_le_mul_of_nonneg_left hr' (Complex.normSq_nonneg _)).trans
      (discard hs hrd hl z hneg.le)


theorem atom_obstruction (hs : Summable fun i => (a i)^2)
    {d : ℕ} (hl : localizes a d) (j : ℕ) (hj : 1+a j ≤ 0)
    (p : ℂ[X]) (hd : p.natDegree ≤ d) :
    value p 0 ≤ ∑' i, cost a 0 p i := by
  apply propagate hs hl hj _ p hd
  intro q _
  apply le_trans _ ((cost_summable hs 0 q).le_tsum j (fun i _ => by
    unfold cost
    rw [pow_zero,mul_one]
    exact mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)))
  unfold cost
  rw [pow_zero,mul_one]
  exact le_mul_of_one_le_left (Complex.normSq_nonneg _) (by nlinarith)

def lift (d : ℕ) (b : ℕ → ℝ) : ℂ[X] :=
  ∑ i ∈ Finset.range (d+1), C (b i:ℂ) * X^i

theorem lifted_degree (d : ℕ) (b : ℕ → ℝ) : (lift d b).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem lifted_value (d : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    value (lift d b) x = (poly (d+1) b x)^2 := by
  have he : (lift d b).eval (x:ℂ) = (poly (d+1) b x:ℂ) := by
    simp [lift,poly,eval_finset_sum]
  unfold value
  rw [he,Complex.normSq_ofReal,sq]

theorem success (hs : Summable fun i => (a i)^2) {d : ℕ}
    (hl : localizes a d) (hf : subtractedFails a d) : ∀ i, 0 < 1+a i := by
  obtain ⟨b,hb⟩ := hf
  intro i
  by_contra! hi
  have he := atom_obstruction hs hl i hi (lift d b) (lifted_degree d b)
  rw [lifted_value,eval_zero] at he
  have hh : cost a 0 (lift d b) = charge a 0 (poly (d+1) b) := by
    funext j
    unfold charge cost
    rw [lifted_value]
  rw [hh,(gram hs _ _ _).2] at he
  exact (not_lt_of_ge he) hb

/-- Same-degree exclusion of an entire ray, including singular forms.
The witness may depend on the tested location. -/
theorem exclude_ray (hs : Summable fun i => (a i)^2) {d : ℕ}
    (hl : localizes a d) (hf : subtractedFails a d) (x : ℝ) (hx : x ≤ 0) :
    ∃ b, form a (d+1) 0 b < (1-x)^2 * (poly (d+1) b x)^2 := by
  by_contra! bad
  have control : ∀ q : ℂ[X], q.natDegree ≤ d → value q x ≤ ∑' i, cost a 0 q i := by
    intro q hq
    have he := Nat.lt_succ_of_le hq
    rw [(complex_gram hs he 0).2]
    let r := fun j => (q.coeff j).re
    let s := fun j => (q.coeff j).im
    have hv : value q x = (poly (d+1) r x)^2 + (poly (d+1) s x)^2 := by
      unfold value poly r s
      rw [Complex.normSq_apply,Polynomial.eval_eq_sum_range' he,
        Complex.re_sum,Complex.im_sum]
      simp_rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
      ring
    have haux : ∀ b, (poly (d+1) b x)^2 ≤ form a (d+1) 0 b := by
      intro b
      exact (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith : 1 ≤ (1-x)^2)).trans (bad b)
    rw [hv]
    exact add_le_add (haux r) (haux s)
  obtain ⟨b,hb⟩ := hf
  have he := propagate hs hl hx control (lift d b) (lifted_degree d b)
  rw [lifted_value,eval_zero] at he
  have hh : cost a 0 (lift d b) = charge a 0 (poly (d+1) b) := by
    funext j
    unfold charge cost
    rw [lifted_value]
  rw [hh,(gram hs _ _ _).2] at he
  exact (not_lt_of_ge he) hb

theorem detector_coeff (M : ℝ) (n : ℕ) :
    ∃ b : ℕ → ℝ, b 0 = 1 ∧ ∀ x, poly (n+2) b x = (1-x/M)^n := by
  let p : ℝ[X] := (1-C (1/M)*X)^n
  have hd : p.natDegree < n+2 := by
    have he : (1-C (1/M)*X).natDegree ≤ 1 := by
      apply (natDegree_sub_le _ _).trans
      refine max_le ?_ ?_
      · simp
      · exact (natDegree_C_mul_le _ _).trans (by simp)
    unfold p
    rw [natDegree_pow]
    have h := Nat.mul_le_mul_left n he
    omega
  have hf : ∀ x, poly (n+2) p.coeff x = (1-x/M)^n := by
    intro x
    unfold poly
    rw [← Polynomial.eval_eq_sum_range' hd]
    simp only [p,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X]
    congr 2
    ring
  refine ⟨p.coeff,?_,hf⟩
  have he := hf 0
  rw [eval_zero] at he
  simpa using he

theorem nonnegative {d : ℕ} (hs : Summable fun i => (a i)^2)
    (h : ∀ i, 0 ≤ 1+a i) : localizes a d := by
  intro b
  rw [← (gram hs _ _ _).2]
  apply tsum_nonneg
  intro i
  unfold charge
  rw [pow_one]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (h i)) (sq_nonneg _)

theorem separated (hs : Summable fun i => (a i)^2) (h : ∀ i, 0 < 1+a i) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, s ≤ 1+a i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  have hf : ∀ n : ℕ, ∃ t : ℝ, 0 < t ∧ ∀ i, i < n → t ≤ 1+a i := by
    intro n
    induction n with
    | zero => exact ⟨1,one_pos,fun i hi => by omega⟩
    | succ n ih =>
      obtain ⟨t,ht,ht'⟩ := ih
      refine ⟨min t (1+a n),lt_min ht (h n),fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
      · exact (min_le_left _ _).trans (ht' i hl)
      exact min_le_right _ _
  obtain ⟨t,ht,hprefix⟩ := hf N
  refine ⟨min t (1/2), lt_min ht (by norm_num), fun i => ?_⟩
  rcases lt_or_ge i N with hi|hi
  · exact (min_le_left _ _).trans (hprefix i hi)
  apply (min_le_right _ _).trans
  have he : (a i)^2 < 1/4 := hN i hi
  nlinarith

theorem finite_sign_decision (hs : Summable fun i => (a i)^2) :
    (∀ i, 0 < 1+a i) ↔
      ∃ d : ℕ, 1 ≤ d ∧ localizes a d ∧ subtractedFails a d := by
  refine ⟨?_,fun ⟨_,_,hl,hf⟩ => success hs hl hf⟩
  intro h
  obtain ⟨s,h0,hp⟩ := separated hs h
  let M := 2+∑' j, (a j)^2
  have hM : 0 < M := by
    have h1 : 0 ≤ ∑' j, (a j)^2 := tsum_nonneg (fun i => sq_nonneg _)
    unfold M
    linarith
  have hu : ∀ i, 1+a i ≤ M := fun i => (le_abs_self _).trans (bounded hs i)
  have hsm := (hp 0).trans (hu 0)
  have hj : 0 ≤ 1-s/M := sub_nonneg.mpr ((div_le_one hM).mpr hsm)
  have ht : (1-s/M)^2 < 1 := by nlinarith [div_pos h0 hM]
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ht).const_mul
    (∑' i, (a i)^2)
  rw [mul_zero] at hl
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨b,hb,he⟩ := detector_coeff M n
  refine ⟨n+1,by omega,nonnegative hs (fun i => (h i).le),b,?_⟩
  rw [hb,one_pow,← (gram hs _ _ _).2]
  have hw := hs.mul_right (((1-s/M)^2)^n)
  refine lt_of_le_of_lt ((gram hs _ _ _).1.tsum_le_tsum ?_ hw) ?_
  · intro i
    unfold charge
    rw [pow_zero,mul_one,he,← pow_mul,mul_comm n, pow_mul]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (sq_nonneg _) _ n
    have hi := sub_nonneg.mpr ((div_le_one hM).mpr (hu i))
    exact pow_le_pow_left₀ hi (sub_le_sub_left (div_le_div_of_nonneg_right (hp i) hM.le) _) 2
  · rw [tsum_mul_right]
    exact hn

theorem negative_detected (hs : Summable fun i => (a i)^2) :
    (∃ j, 1+a j < 0) ↔ ∃ d : ℕ, 1 ≤ d ∧ ¬localizes a d := by
  constructor
  · rintro ⟨j,hj⟩
    let M := 2+∑' i, (a i)^2
    let B := (∑' i, (a i)^2) * M
    have hM : 0 < M := by
      have h1 : 0 ≤ ∑' i, (a i)^2 := tsum_nonneg (fun i => sq_nonneg _)
      unfold M
      linarith
    have hu : ∀ i, 1+a i ≤ M := fun i => (le_abs_self _).trans (bounded hs i)
    have hp : 1 < (1-(1+a j)/M)^2 := by
      have h := div_neg_of_neg_of_pos hj hM
      nlinarith
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B/(-(1+a j))) hp
    obtain ⟨b,_,he⟩ := detector_coeff M n
    have hb : ∀ i, charge a 1 (poly (n+2) b) i ≤ (a i)^2*M := by
      intro i
      unfold charge
      rw [pow_one,he,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rcases le_total (1+a i) 0 with hi|hi
      · exact (mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)).trans hM.le
      apply le_trans _ (hu i)
      apply mul_le_of_le_one_right hi
      have hs' : 0 ≤ 1-(1+a i)/M := sub_nonneg.mpr ((div_le_one hM).mpr (hu i))
      exact pow_le_one₀ (pow_nonneg hs' n) (pow_le_one₀ hs'
        (sub_le_self _ (div_nonneg hi hM.le)))
    have hj' : B < (a j)^2*M - charge a 1 (poly (n+2) b) j := by
      have ht := (div_lt_iff₀ (neg_pos.mpr hj)).mp hn
      unfold charge
      rw [pow_one,he,← pow_mul,mul_comm n,pow_mul]
      apply ht.trans_le
      have hw := mul_nonneg (show 0 ≤ (a j)^2-1 by nlinarith)
        (mul_nonneg (neg_nonneg.mpr hj.le) (pow_nonneg (sq_nonneg (1-(1+a j)/M)) n))
      nlinarith only [hw,mul_nonneg (sq_nonneg (a j)) hM.le]
    have hw := hs.mul_right M
    obtain ⟨hc,hc'⟩ := gram hs (n+2) 1 b
    have htotal := (hw.sub hc).le_tsum j (fun i _ => sub_nonneg.mpr (hb i))
    have hbad := hj'.trans_le htotal
    rw [hw.tsum_sub hc,tsum_mul_right,hc'] at hbad
    refine ⟨n+2,by omega,fun h => ?_⟩
    unfold B at hbad
    linarith [h b]
  rintro ⟨d,_,h⟩
  by_contra! h0
  exact h (nonnegative hs h0)

open Matrix

def matrix (a : ℕ → ℝ) (d k : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => moment a (i.val+j.val+k)

def atom (d : ℕ) : Fin (d+1) → ℝ := fun i => 0^i.val

def subtracted (a : ℕ → ℝ) (d : ℕ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  matrix a (d+1) 0 - vecMulVec (atom d) (atom d)

theorem represent {d : ℕ} (x : Fin d → ℝ) :
    ∃ b : ℕ → ℝ, x = fun i => b i.val := by
  refine ⟨fun i => if h : i < d then x ⟨i,h⟩ else 0,?_⟩
  funext i
  simp [i.isLt]

theorem matrix_form (a : ℕ → ℝ) (d k : ℕ) (b : ℕ → ℝ) :
    let v : Fin d → ℝ := fun i => b i.val
    star v ⬝ᵥ (matrix a d k *ᵥ v) = form a d k b := by
  dsimp only
  simp only [matrix,form,dotProduct,mulVec,Finset.sum_range,
    Pi.star_apply, star_trivial,Matrix.of_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem atom_dot (d : ℕ) (b : ℕ → ℝ) :
    atom d ⬝ᵥ (fun i => b i.val) = b 0 := by
  unfold dotProduct atom
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ h
    have h' : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [zero_pow h']
  · simp

theorem subtracted_form (a : ℕ → ℝ) (d : ℕ) (b : ℕ → ℝ) :
    let v : Fin (d+1) → ℝ := fun i => b i.val
    star v ⬝ᵥ (subtracted a d *ᵥ v) = form a (d+1) 0 b - (b 0)^2 := by
  dsimp only
  rw [subtracted,sub_mulVec,dotProduct_sub,matrix_form,vecMulVec_mulVec,atom_dot]
  congr 1
  simp only [dotProduct, Pi.star_apply,star_trivial, Pi.smul_apply,MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op]
  rw [Finset.sum_eq_single 0]
  · simp [atom,sq]
  · intro i _ h
    have h' : i.val ≠ 0 := fun e => h (Fin.ext e)
    simp [atom,zero_pow h']
  · simp

theorem localizes_iff (a : ℕ → ℝ) (d : ℕ) :
    localizes a d ↔ (matrix a d 1).PosSemidef := by
  constructor
  · intro h
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simp [matrix, Nat.add_comm i.val j.val]
    intro x
    obtain ⟨b,rfl⟩ := represent x
    rw [matrix_form]
    exact h b
  intro h b
  rw [← matrix_form]
  exact h.dotProduct_mulVec_nonneg _

theorem subtracted_iff (a : ℕ → ℝ) (d : ℕ) :
    subtractedFails a d ↔ ¬(subtracted a d).PosSemidef := by
  constructor
  · rintro ⟨b,hb⟩ h
    have he := h.dotProduct_mulVec_nonneg (fun i => b i.val)
    rw [subtracted_form] at he
    exact (not_le.mpr hb) (sub_nonneg.mp he)
  intro h
  by_contra hf
  unfold subtractedFails at hf
  push Not at hf
  apply h
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [subtracted,matrix, Nat.add_comm i.val j.val, vecMulVec_apply, mul_comm]
  intro x
  obtain ⟨b,rfl⟩ := represent x
  rw [subtracted_form]
  exact sub_nonneg.mpr (hf b)

theorem hankel_decision (hs : Summable fun i => (a i)^2) :
    ((∀ i, 0 < 1+a i) ↔ ∃ d : ℕ, 1 ≤ d ∧ (matrix a d 1).PosSemidef ∧
        ¬(subtracted a d).PosSemidef) ∧
    ((∃ j, 1+a j < 0) ↔ ∃ d : ℕ, 1 ≤ d ∧ ¬(matrix a d 1).PosSemidef) := by
  simp only [← localizes_iff,← subtracted_iff]
  exact ⟨finite_sign_decision hs, negative_detected hs⟩

/-- Fixed degree characterization at threshold zero. -/
theorem left_ray_iff (hs : Summable fun i => (a i)^2) (d : ℕ) :
    ((matrix a d 1).PosSemidef ∧ ¬(subtracted a d).PosSemidef) ↔
      ∀ x : ℝ, x ≤ 0 → ∃ b, form a (d+1) 0 b < (1-x)^2 * (poly (d+1) b x)^2 := by
  rw [← localizes_iff,← subtracted_iff]
  constructor
  · exact fun h => exclude_ray hs h.1 h.2
  intro h
  constructor
  · apply nonnegative hs
    intro i
    by_contra! hi
    obtain ⟨b,hb⟩ := h (1+a i) hi.le
    obtain ⟨hf,hg⟩ := gram hs (d+1) 0 b
    have hm := hf.le_tsum i (fun j _ => by
      unfold charge
      rw [pow_zero,mul_one]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hg,charge,pow_zero,mul_one] at hm
    rw [show 1-(1+a i) = -a i by ring,neg_sq] at hb
    exact not_lt_of_ge hm hb
  obtain ⟨b,hb⟩ := h 0 le_rfl
  exact ⟨b,by simpa [eval_zero] using hb⟩

def weightedAtom (d : ℕ) (x : ℝ) : Fin (d+1) → ℝ := fun i => (1-x)*x^i.val

def testAt (a : ℕ → ℝ) (d : ℕ) (x : ℝ) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  matrix a (d+1) 0 - vecMulVec (weightedAtom d x) (weightedAtom d x)

theorem at_form (a : ℕ → ℝ) (d : ℕ) (x : ℝ) (b : ℕ → ℝ) :
    let v : Fin (d+1) → ℝ := fun i => b i.val
    star v ⬝ᵥ (testAt a d x *ᵥ v) =
      form a (d+1) 0 b - (1-x)^2 * (poly (d+1) b x)^2 := by
  have dot : weightedAtom d x ⬝ᵥ (fun i => b i.val) = (1-x)*poly (d+1) b x := by
    simp only [weightedAtom,dotProduct,poly,Finset.sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  dsimp only
  rw [testAt,sub_mulVec,dotProduct_sub,matrix_form,vecMulVec_mulVec,dot]
  congr 1
  rw [← mul_pow, sq]
  let q := (1-x)*poly (d+1) b x
  calc
    _ = (weightedAtom d x ⬝ᵥ (fun i => b i.val)) * q := by
      simp only [dotProduct, Pi.star_apply,star_trivial,Pi.smul_apply,
        MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,Finset.sum_mul,q]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [dot]

theorem left_ray_matrices (hs : Summable fun i => (a i)^2) (d : ℕ) :
    ((matrix a d 1).PosSemidef ∧ ¬(subtracted a d).PosSemidef) ↔
      ∀ x : ℝ, x ≤ 0 → ¬(testAt a d x).PosSemidef := by
  rw [left_ray_iff hs]
  constructor
  · intro h x hx hp
    obtain ⟨b,hb⟩ := h x hx
    have he := hp.dotProduct_mulVec_nonneg (fun i => b i.val)
    rw [at_form] at he
    exact not_lt_of_ge (sub_nonneg.mp he) hb
  intro h x hx
  by_contra! he
  apply h x hx
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [testAt,matrix, Nat.add_comm i.val j.val,vecMulVec_apply,mul_comm]
  intro v
  obtain ⟨b,rfl⟩ := represent v
  rw [at_form]
  exact sub_nonneg.mpr (he b)

def feasible (a : ℕ → ℝ) (d : ℕ) : Set ℝ :=
  {x | x ≤ 1 ∧ (testAt a d x).PosSemidef}

theorem test_iff (a : ℕ → ℝ) (d : ℕ) (x : ℝ) :
    (testAt a d x).PosSemidef ↔
    ∀ b, (1-x)^2 * (poly (d+1) b x)^2 ≤ form a (d+1) 0 b := by
  constructor
  · intro h b
    have ht := h.dotProduct_mulVec_nonneg (fun i => b i.val)
    rw [at_form] at ht
    exact sub_nonneg.mp ht
  intro h
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [testAt,matrix, Nat.add_comm i.val j.val,vecMulVec_apply,mul_comm]
  intro v
  obtain ⟨b,rfl⟩ := represent v
  rw [at_form]
  exact sub_nonneg.mpr (h b)

theorem feasible_closed (a : ℕ → ℝ) (d : ℕ) : IsClosed (feasible a d) := by
  have he : feasible a d =
      Set.Iic 1 ∩ ⋂ b, {x : ℝ | (1-x)^2 * (poly (d+1) b x)^2 ≤ form a (d+1) 0 b} := by
    ext x
    simp [feasible,test_iff]
  rw [he]
  refine isClosed_Iic.inter (isClosed_iInter fun b => ?_)
  have hp : Continuous (poly (d+1) b) := by
    unfold poly
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_id.pow i))
  exact isClosed_le (((continuous_const.sub continuous_id).pow 2).mul (hp.pow 2)) continuous_const

theorem feasible_bounded (a : ℕ → ℝ) (d : ℕ) : BddBelow (feasible a d) := by
  let b : ℕ → ℝ := fun j => if j = 0 then 1 else 0
  refine ⟨-form a (d+1) 0 b, ?_⟩
  intro x hx
  have he := (test_iff a d x).mp hx.2 b
  have hp : poly (d+1) b x = 1 := by
    unfold poly
    rw [Finset.sum_eq_single 0]
    · simp [b]
    · intro i _ hi
      simp [b,hi]
    · simp
  rw [hp] at he
  nlinarith [sq_nonneg x]

theorem feasible_min (hs : Summable fun i => (a i)^2) (d : ℕ) :
    IsLeast (feasible a d) (sInf (feasible a d)) := by
  have h1 : (1:ℝ) ∈ feasible a d := by
    refine ⟨le_rfl,(test_iff a d _).mpr fun b => ?_⟩
    rw [← (gram hs _ _ _).2,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul]
    apply tsum_nonneg
    intro i
    unfold charge
    rw [pow_zero,mul_one]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb := feasible_bounded a d
  exact ⟨(feasible_closed a d).csInf_mem ⟨1,h1⟩ hb, fun _ hx => csInf_le hb hx⟩

theorem zero_threshold (hs : Summable fun i => (a i)^2) (d : ℕ) :
    0 < sInf (feasible a d) ↔
      (matrix a d 1).PosSemidef ∧ ¬(subtracted a d).PosSemidef := by
  rw [left_ray_matrices hs]
  have hm := feasible_min hs d
  constructor
  · intro h x hx ht
    exact not_le_of_gt h ((hm.2 (show x ∈ feasible a d from ⟨hx.trans zero_le_one,ht⟩)).trans hx)
  intro h
  by_contra! ht
  exact h _ ht hm.1.2

theorem lower_nested (hs : Summable fun i => (a i)^2) :
    Monotone fun d => sInf (feasible a d) := by
  intro d e h
  have hm := (feasible_min hs e).1
  apply (feasible_min hs d).2
  refine ⟨hm.1,(test_iff a d _).mpr fun b => ?_⟩
  let w : ℕ → ℝ := fun i => if i < d+1 then b i else 0
  have hp : poly (e+1) w = poly (d+1) b := by
    funext x
    unfold poly
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
      (f := fun i => w i*x^i) (by
        intro i _ hi
        simp only [Finset.mem_range] at hi
        change (if i < d+1 then b i else 0) * x^i = 0
        rw [if_neg (show ¬i<d+1 from hi),zero_mul])]
    apply Finset.sum_congr rfl
    intro i hi
    unfold w
    rw [if_pos (show i<d+1 from Finset.mem_range.mp hi)]
  have ht := (test_iff a e _).mp hm.2 w
  rw [← (gram hs _ _ _).2, hp, (gram hs _ _ _).2] at ht
  exact ht

theorem lower_le (hs : Summable fun i => (a i)^2) (d : ℕ) :
    sInf (feasible a d) ≤ sInf (Set.range fun i => 1+a i) := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨i,rfl⟩
  rcases le_total (1+a i) 1 with hi|hi
  · apply (feasible_min hs d).2
    refine ⟨hi, (test_iff a d _).mpr fun b => ?_⟩
    obtain ⟨hc,he⟩ := gram hs (d+1) 0 b
    have ht := hc.le_tsum i (fun j _ => by
      unfold charge
      rw [pow_zero,mul_one]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [he,charge,pow_zero,mul_one] at ht
    rw [show 1-(1+a i) = -a i by ring,neg_sq]
    exact ht
  exact (feasible_min hs d).1.1.trans hi

theorem comparison_coeff (M z : ℝ) (n : ℕ) :
    ∃ b : ℕ → ℝ, ∀ x, poly (n+1) b x = ((M-x)/(M-z))^n := by
  let p : ℝ[X] := (C ((M-z)⁻¹) * (C M - X))^n
  have hd : p.natDegree < n+1 := by
    have he : (C M - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    unfold p
    rw [natDegree_pow]
    have h := Nat.mul_le_mul_left n ((natDegree_C_mul_le (M-z)⁻¹ _).trans he)
    omega
  refine ⟨p.coeff, fun x => ?_⟩
  unfold poly
  rw [← Polynomial.eval_eq_sum_range' hd]
  simp only [p,eval_pow,eval_mul,eval_sub,eval_C,eval_X,div_eq_mul_inv,mul_comm]

theorem lower_limit (hs : Summable fun i => (a i)^2) :
    Tendsto (fun d => sInf (feasible a d)) atTop
      (nhds (sInf (Set.range fun i => 1+a i))) := by
  let L := sInf (Set.range fun i => 1+a i)
  let M := 2+∑' i, (a i)^2
  have hb : BddBelow (Set.range fun i => 1+a i) := by
    refine ⟨-M,?_⟩
    rintro _ ⟨i,rfl⟩
    exact (abs_le.mp (bounded hs i)).1
  have hl : ∀ i, L ≤ 1+a i := fun i => csInf_le hb ⟨i,rfl⟩
  have hu : ∀ i, 1+a i ≤ M := fun i => (le_abs_self _).trans (bounded hs i)
  have hL : L ≤ 1 := by
    by_contra! h
    obtain ⟨i,hi⟩ := (hs.tendsto_atTop_zero.eventually
      (gt_mem_nhds (sq_pos_of_pos (sub_pos.mpr h)))).exists
    change (a i)^2 < (L-1)^2 at hi
    exact not_le_of_gt hi (pow_le_pow_left₀ (by linarith) (by linarith [hl i]) 2)
  apply tendsto_order.mpr
  constructor
  · intro z hz
    change z < L at hz
    have hm := (hl 0).trans (hu 0)
    have hw : 0 < M-z := by linarith
    let t := (M-L)/(M-z)
    have ht : 0 ≤ t := div_nonneg (by linarith) hw.le
    have ht' : t < 1 := (div_lt_one hw).mpr (by linarith)
    have hj : t^2 < 1 := by nlinarith
    have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hj).const_mul
      (∑' i, (a i)^2)
    rw [mul_zero] at hg
    have hz' : 0 < (1-z)^2 := sq_pos_of_pos (by linarith)
    obtain ⟨n,hn⟩ := (hg.eventually (gt_mem_nhds hz')).exists
    suffices hh : z < sInf (feasible a n) from
      (eventually_ge_atTop n).mono (fun _ hd => hh.trans_le (lower_nested hs hd))
    by_contra! hh
    obtain ⟨b,he⟩ := comparison_coeff M z n
    have hp : 1 ≤ (poly (n+1) b (sInf (feasible a n)))^2 := by
      rw [he]
      exact one_le_pow₀ (one_le_pow₀ ((one_le_div hw).mpr (by linarith)))
    have he' := (test_iff a n _).mp (feasible_min hs n).1.2 b
    have ha : (1-z)^2 ≤ form a (n+1) 0 b :=
      (show (1-z)^2 ≤ (1-sInf (feasible a n))^2 by
        apply pow_le_pow_left₀ <;> linarith).trans
        ((le_mul_of_one_le_right (sq_nonneg _) hp).trans he')
    rw [← (gram hs _ _ _).2] at ha
    have hg' := hs.mul_right ((t^2)^n)
    have hupper : ∀ i, charge a 0 (poly (n+1) b) i ≤ (a i)^2*(t^2)^n := by
      intro i
      unfold charge
      rw [pow_zero,mul_one,he,← pow_mul,mul_comm n,pow_mul]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply pow_le_pow_left₀ (sq_nonneg _) _ n
      exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (hu i)) hw.le)
        (div_le_div_of_nonneg_right (sub_le_sub_left (hl i) _) hw.le) 2
    have htotal := ha.trans ((gram hs _ _ _).1.tsum_le_tsum hupper hg')
    rw [tsum_mul_right] at htotal
    exact not_le_of_gt hn htotal
  intro z hz
  exact Eventually.of_forall (fun d => (lower_le hs d).trans_lt hz)

end
#print axioms moment
#print axioms poly
#print axioms form
#print axioms localizes
#print axioms subtractedFails
#print axioms charge
#print axioms bounded
#print axioms monomial
#print axioms expansion
#print axioms gram
#print axioms eval_zero
#print axioms value
#print axioms cost
#print axioms cost_sum
#print axioms complex_gram
#print axioms cost_summable
#print axioms discard
#print axioms product_at_left
#print axioms right_roots
#print axioms propagate
#print axioms atom_obstruction
#print axioms lift
#print axioms lifted_degree
#print axioms lifted_value
#print axioms success
#print axioms exclude_ray
#print axioms detector_coeff
#print axioms nonnegative
#print axioms separated
#print axioms finite_sign_decision
#print axioms negative_detected
#print axioms matrix
#print axioms atom
#print axioms subtracted
#print axioms represent
#print axioms matrix_form
#print axioms atom_dot
#print axioms subtracted_form
#print axioms localizes_iff
#print axioms subtracted_iff
#print axioms hankel_decision
#print axioms left_ray_iff
#print axioms weightedAtom
#print axioms testAt
#print axioms at_form
#print axioms left_ray_matrices
#print axioms feasible
#print axioms test_iff
#print axioms feasible_closed
#print axioms feasible_bounded
#print axioms feasible_min
#print axioms zero_threshold
#print axioms lower_nested
#print axioms lower_le
#print axioms comparison_coeff
#print axioms lower_limit
end Filter129.Hankel

