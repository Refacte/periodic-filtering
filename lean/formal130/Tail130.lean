import Budget130
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sharp cost of failure with eventual restoration

Section 822, Theorem 305. At index i, the sequence entry is the signed derivative
reading for m = p + 2i. The transition with index i goes to i+1. The variable
price sets use HasSum to express the actual infinite debit. The proof uses the
finite optimum in Budget130 and restores the original sequence after just one
free step. In particular every_change proves summability for every such input.

The ratio calculation and finite coefficient changes are proved below. The
decomposition and bounds on the supplied sequences remain hypotheses. This
file makes no claim that a changed sequence solves the stationary equations.
-/

open Filter129.Innovation Filter130.Budget Finset Filter Topology

namespace Filter130.Tail
noncomputable section

/-- One summable envelope covers both the restart and the untouched differences. -/
def charge (r z : ℕ → ℝ) (i : ℕ) : ℝ :=
  z (i+1)^2 / (1-r i^2) + debit z r i

/-- The first free step is to zero. All entries after it are copied from z. -/
def restore (z y : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if i ≤ n then y i else if i = n+1 then 0 else z i

variable (r : ℕ → ℝ) (h : ∀ i, 0 < r i) (g : ∀ i, r i < 1)
include h g

theorem debit_nonneg (x : ℕ → ℝ) (i : ℕ) : 0 ≤ debit x r i :=
  div_nonneg (sq_nonneg _) (by nlinarith [h i, g i])

theorem restore_step (z y : ℕ → ℝ) (n : ℕ) (hy : y n ≤ 0)
    (i : ℕ) (hi : n ≤ i) : debit (restore z y n) r i ≤ charge r z i := by
  have hd : 0 < 1-r i^2 := by nlinarith [h i,g i]
  have hz := debit_nonneg r h g z i
  have hn := div_nonneg (sq_nonneg (z (i+1))) hd.le
  unfold charge
  by_cases he : i = n
  · subst i
    have hh : r n*y n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (h n).le hy
    apply le_trans _ (add_nonneg hn hz)
    simp [debit, negpart, restore, max_eq_left hh]
  by_cases he' : i = n+1
  · apply le_trans _ (le_add_of_nonneg_right hz)
    apply div_le_div_of_nonneg_right _ hd.le
    have hv : restore z y n (i+1) = z (i+1) := by
      unfold restore
      rw [if_neg (by omega), if_neg (by omega)]
    have hw : restore z y n i = 0 := by
      unfold restore
      rw [if_neg (by omega), if_pos he']
    rw [hv,hw,mul_zero,sub_zero]
    unfold negpart
    rcases le_total 0 (-z (i+1)) with hh|hh
    · rw [max_eq_right hh,neg_sq]
    · rw [max_eq_left hh,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
  · apply le_trans _ (le_add_of_nonneg_left hn)
    have hv (k : ℕ) (hk : i ≤ k) : restore z y n k = z k := by
      unfold restore
      rw [if_neg (by omega), if_neg (by omega)]
    unfold debit
    rw [hv i le_rfl,hv (i+1) (by omega)]

theorem restore_bound (z y : ℕ → ℝ) (n : ℕ) (hy : y n ≤ 0)
    (hs : Summable (charge r z)) (m : ℕ) :
    price r (restore z y n) m ≤
      price r y n + (∑' i, charge r z i) - ∑ i ∈ range n, charge r z i := by
  have ha : price r (restore z y n) n = price r y n := by
    apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    unfold debit restore
    rw [if_pos (show i+1 ≤ n by omega),if_pos (show i ≤ n by omega)]
  have hz (i : ℕ) : 0 ≤ charge r z i :=
    add_nonneg (div_nonneg (sq_nonneg _) (by nlinarith [h i,g i]))
      (debit_nonneg r h g z i)
  have hb (k : ℕ) (hk : n ≤ k) :
      price r (restore z y n) k ≤
        price r y n + (∑ i ∈ range k, charge r z i) - ∑ i ∈ range n, charge r z i := by
    induction k, hk using Nat.le_induction with
    | base => rw [ha]; linarith
    | succ k hk ih =>
      unfold price at ih ⊢
      rw [sum_range_succ, sum_range_succ (charge r z) k]
      linarith [restore_step r h g z y n hy k hk]
  let k := max m n
  have hc : price r (restore z y n) m ≤ price r (restore z y n) k :=
    sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left m n))
      (fun i _ _ => debit_nonneg r h g (restore z y n) i)
  have hd := hs.sum_le_tsum (range k) (fun i _ => hz i)
  linarith [hb k (le_max_right m n)]

omit h g in
theorem limit (z A : ℕ → ℝ) (c : ℝ)
    (hp : Tendsto (decay r) atTop (𝓝 0)) (ha : Tendsto A atTop (𝓝 c))
    (hs : Summable (charge r z)) :
    Tendsto (fun n => (A n + decay r n * z 0)^2 / (1-decay r n^2)
      + (∑' i, charge r z i) - ∑ i ∈ range n, charge r z i) atTop (𝓝 (c^2)) := by
  have hnum := (ha.add (hp.mul_const (z 0))).pow 2
  have hden := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub (hp.pow 2)
  have hq := hnum.div hden (by norm_num)
  have hv := (hq.add_const (∑' i, charge r z i)).sub hs.tendsto_sum_tsum_nat
  simpa using hv

/-- Exact costs of failures with fixed initial value and only finitely many changes. -/
def prices (r z A : ℕ → ℝ) : Set ℝ :=
  {v | ∃ x : ℕ → ℝ, x 0 = z 0 ∧ (∀ᶠ i in atTop, x i = z i) ∧
    (∃ n, x (n+1) ≤ -A (n+1)) ∧ HasSum (debit x r) v}

theorem strict (z A : ℕ → ℝ) (c v : ℝ) (h0 : 0 ≤ z 0) (hc : 0 ≤ c)
    (hA : ∀ n, c < A (n+1)) (hv : v ∈ prices r z A) : c^2 < v := by
  obtain ⟨x,hx0,_,⟨n,hn⟩,hs⟩ := hv
  have hu := iteration x r (fun i => (h i).le) g (n+1)
  have hfirst : negpart (x 0) = 0 := by
    rw [hx0,negpart,max_eq_left (neg_nonpos.mpr h0)]
  rw [hfirst,zero_pow (by decide : 2 ≠ 0),zero_add] at hu
  have hb : c < negpart (x (n+1)) :=
    lt_of_lt_of_le (by linarith [hA n] : c < -x (n+1)) (le_max_right _ _)
  have hh := hs.summable.sum_le_tsum (range (n+1))
    (fun i _ => debit_nonneg r h g x i)
  rw [hs.tsum_eq] at hh
  exact (by nlinarith : c^2 < negpart (x (n+1))^2).trans_le (hu.trans hh)

theorem feasible (z A : ℕ → ℝ) (c B : ℝ) (h0 : 0 ≤ z 0) (hc : 0 ≤ c)
    (hA : ∀ n, c < A (n+1)) (hp : Tendsto (decay r) atTop (𝓝 0))
    (ha : Tendsto A atTop (𝓝 c)) (hs : Summable (charge r z)) :
    (∃ v ∈ prices r z A, v ≤ B) ↔ c^2 < B := by
  constructor
  · rintro ⟨v,hv,hb⟩
    exact (strict r h g z A c v h0 hc hA hv).trans_le hb
  intro hb
  have ht := (limit r z A c hp ha hs).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hb).exists
  let j := n+1
  let C := (A j + decay r j * z 0)^2 / (1-decay r j^2)
  change C + (∑' i, charge r z i) - (∑ i ∈ range j, charge r z i) < B at hn
  have hpos : 0 ≤ A j := hc.trans (hA n).le
  obtain ⟨y,h0y,hy,hcst⟩ :=
    (first_failure r h g (z 0) (A j) C h0 hpos n).mpr le_rfl
  let x := restore z y j
  have hy' : y j ≤ 0 := hy.trans (neg_nonpos.mpr hpos)
  have hu (m : ℕ) : price r x m ≤ B := by
    apply (restore_bound r h g z y j hy' hs m).trans
    change price r y j ≤ C at hcst
    linarith
  have hx : Summable (debit x r) := summable_of_sum_range_le (debit_nonneg r h g x) hu
  refine ⟨_,⟨x,?_,?_,⟨n,?_⟩,hx.hasSum⟩,hx.tsum_le_of_sum_range_le hu⟩
  · exact (if_pos (Nat.zero_le j)).trans h0y
  · filter_upwards [eventually_ge_atTop (j+2)] with i hi
    unfold x restore
    rw [if_neg (by omega),if_neg (by omega)]
  · change restore z y j j ≤ -A j
    rw [restore,if_pos le_rfl]
    exact hy

theorem sharp (z A : ℕ → ℝ) (c : ℝ) (h0 : 0 ≤ z 0) (hc : 0 ≤ c)
    (hA : ∀ n, c < A (n+1)) (hp : Tendsto (decay r) atTop (𝓝 0))
    (ha : Tendsto A atTop (𝓝 c)) (hs : Summable (charge r z)) :
    IsGLB (prices r z A) (c^2) ∧ c^2 ∉ prices r z A := by
  have hlo (v : ℝ) := strict r h g z A c v h0 hc hA
  refine ⟨⟨fun {v} hv => (hlo v hv).le, ?_⟩,fun he => (lt_irrefl _) (hlo _ he)⟩
  intro t ht
  by_contra! hlt
  obtain ⟨v,hv,hs'⟩ := (feasible r h g z A c ((c^2+t)/2) h0 hc hA hp ha hs).mpr
    (by linarith)
  linarith [ht hv]

#print axioms debit_nonneg
#print axioms restore_step
#print axioms restore_bound
#print axioms limit
#print axioms strict
#print axioms feasible
#print axioms sharp

theorem every_change (z x : ℕ → ℝ) (hs : Summable (charge r z))
    (hx : ∀ᶠ i in atTop, x i = z i) : Summable (debit x r) := by
  have hu : Summable (debit z r) := Summable.of_nonneg_of_le
    (debit_nonneg r h g z) (fun i => le_add_of_nonneg_left
      (div_nonneg (sq_nonneg _) (by nlinarith [h i,g i]))) hs
  apply hu.congr_atTop
  filter_upwards [hx,(tendsto_add_atTop_nat 1).eventually hx] with i hi hi'
  unfold debit
  rw [hi,hi']

#print axioms every_change

end
noncomputable section

/-- The transition from i to i+1 in Section 820 uses m = p + 2(i+1). -/
def ratio (p : ℝ) (i : ℕ) := (p + 2*(i:ℝ) - 18)/(p + 2*(i:ℝ) + 6)

variable (p : ℝ) (hp : 249 ≤ p)
include hp

theorem ratio_mem (i : ℕ) : 0 < ratio p i ∧ ratio p i < 1 := by
  have hi : 0 ≤ (i:ℝ) := by positivity
  have hd : 0 < p + 2*(i:ℝ) + 6 := by linarith
  exact ⟨div_pos (by linarith) hd,(div_lt_one hd).mpr (by linarith)⟩

theorem ratio_product (n : ℕ) :
    decay (ratio p) n * (p+2*(n:ℝ)+4) ≤ p+4 := by
  induction n with
  | zero => simp [decay]
  | succ n ih =>
    have hi : 0 ≤ (n:ℝ) := by positivity
    have hd : 0 < p + 2*(n:ℝ) + 6 := by linarith
    have hdec := (bounds (ratio p) (fun i => (ratio_mem p hp i).1)
      (fun i => (ratio_mem p hp i).2) n).1
    rw [decay]
    calc
      _ = decay (ratio p) n * (p+2*(n:ℝ)-18) := by
        rw [Nat.cast_succ,show p+2*((n:ℝ)+1)+4 = p+2*(n:ℝ)+6 by ring]
        unfold ratio
        rw [mul_comm _ (decay _ _),mul_assoc,div_mul_cancel₀ _ hd.ne']
      _ ≤ _ := by linarith

theorem ratio_limit : Tendsto (decay (ratio p)) atTop (𝓝 0) := by
  have hh : Tendsto (fun i : ℕ => p+2*(i:ℝ)+4) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
    intro i
    have : 0 ≤ (i:ℝ) := by positivity
    linarith
  have hu : Tendsto (fun i : ℕ => (p+4)/(p+2*(i:ℝ)+4)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_def] using
      hh.inv_tendsto_atTop.const_mul (p+4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu ?_ ?_
  · intro i
    exact (bounds (ratio p) (fun j => (ratio_mem p hp j).1)
      (fun j => (ratio_mem p hp j).2) i).1.le
  · intro i
    have : 0 ≤ (i:ℝ) := by positivity
    exact (le_div_iff₀ (by linarith : 0 < p+2*(i:ℝ)+4)).mpr (ratio_product p hp i)

omit hp in
theorem scalar_charge (a b r w : ℝ) (hr : 0 < r) (hg : r < 1)
    (hid : (1-r)*w = 24) :
    b^2/(1-r^2) + negpart (b-r*a)^2/(1-r^2) ≤ w*a^2 + w*b^2 := by
  have hd : 0 < 1-r^2 := by nlinarith
  have hv : (r*a)^2 ≤ a^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  have he : negpart (b-r*a)^2 ≤ 2*(a^2+b^2) := by
    unfold negpart
    rcases le_total 0 (-(b-r*a)) with ht|ht
    · rw [max_eq_right ht,neg_sq]
      nlinarith [sq_nonneg (b+r*a)]
    · rw [max_eq_left ht]
      nlinarith [sq_nonneg a,sq_nonneg b]
  have hl : 3 ≤ w*(1-r^2) := by
    rw [show w*(1-r^2) = ((1-r)*w)*(1+r) by ring,hid]
    linarith
  rw [← add_div, div_le_iff₀ hd, ← mul_add, mul_comm w, mul_assoc]
  exact le_trans (by nlinarith : b^2 + negpart (b-r*a)^2 ≤ (a^2+b^2)*3)
    (mul_le_mul_of_nonneg_left hl (by positivity))

def weighted (p : ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ := (p+2*(i:ℝ)+6)*z i^2

theorem ratio_charge (z : ℕ → ℝ) (hz : Summable (weighted p z)) :
    Summable (charge (ratio p) z) := by
  have hs := (summable_nat_add_iff 1).mpr hz
  apply Summable.of_nonneg_of_le _ _ (hz.add hs)
  · intro i
    have hm := ratio_mem p hp i
    have hd : 0 < 1-ratio p i^2 := by nlinarith [hm.1,hm.2]
    exact add_nonneg (div_nonneg (sq_nonneg _) hd.le) (div_nonneg (sq_nonneg _) hd.le)
  · intro i
    have hi : 0 ≤ (i:ℝ) := by positivity
    have hw : 0 < p+2*(i:ℝ)+6 := by linarith
    have hm := ratio_mem p hp i
    have hid : (1-ratio p i)*(p+2*(i:ℝ)+6) = 24 := by
      unfold ratio
      rw [sub_mul,div_mul_cancel₀ _ hw.ne']
      ring
    apply (scalar_charge (z i) (z (i+1)) _ _ hm.1 hm.2 hid).trans
    unfold weighted
    rw [Nat.cast_succ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

#print axioms ratio_mem
#print axioms ratio_product
#print axioms ratio_limit
#print axioms scalar_charge
#print axioms ratio_charge

/-- A quadratic decay envelope suffices for the original tail. -/
theorem weighted_summable (z : ℕ → ℝ) (C : ℝ)
    (hz : ∀ i : ℕ, |z i| * ((i:ℝ)+1)^2 ≤ C) : Summable (weighted p z) := by
  let K := 2*(p+6)*C^2
  have hK : 0 ≤ K := mul_nonneg (by linarith) (sq_nonneg _)
  have step (i : ℕ) : weighted p z i ≤ K/((i:ℝ)+1) - K/((i:ℝ)+2) := by
    have hi : 0 ≤ (i:ℝ) := by positivity
    have h1 : 0 < (i:ℝ)+1 := by linarith
    have h2 : 0 < (i:ℝ)+2 := by linarith
    have hs : (z i)^2*((i:ℝ)+1)^4 ≤ C^2 := by
      have hm := pow_le_pow_left₀ (by positivity) (hz i) 2
      rw [mul_pow,sq_abs,← pow_mul] at hm
      exact hm
    have hw : p+2*(i:ℝ)+6 ≤ (p+6)*((i:ℝ)+1) := by nlinarith
    have hh : (p+2*(i:ℝ)+6)*(((i:ℝ)+1)*((i:ℝ)+2)) ≤
        2*(p+6)*((i:ℝ)+1)^4 := by
      calc
        _ ≤ ((p+6)*((i:ℝ)+1))*(((i:ℝ)+1)*(2*((i:ℝ)+1))) :=
          mul_le_mul hw (mul_le_mul_of_nonneg_left (by linarith) h1.le)
            (mul_nonneg h1.le h2.le) (mul_nonneg (by linarith) h1.le)
        _ = 2*(p+6)*((i:ℝ)+1)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith) (by decide : 3 ≤ 4)) (by linarith)
    rw [show K/((i:ℝ)+1) - K/((i:ℝ)+2) =
      K/(((i:ℝ)+1)*((i:ℝ)+2)) by field_simp; ring,
      le_div_iff₀ (mul_pos h1 h2)]
    unfold weighted
    calc
      _ = ((p+2*(i:ℝ)+6)*(((i:ℝ)+1)*((i:ℝ)+2)))*(z i)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hh (sq_nonneg (z i))).trans (by
        rw [mul_assoc,mul_comm (((i:ℝ)+1)^4)]
        exact mul_le_mul_of_nonneg_left hs (by linarith))
  apply summable_of_sum_range_le (c := K)
  · intro i
    have hi : 0 ≤ (i:ℝ) := by positivity
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · intro n
    have aux : ∑ i ∈ range n, weighted p z i ≤ K-K/((n:ℝ)+1) := by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ,Nat.cast_succ,show (m:ℝ)+1+1 = (m:ℝ)+2 by ring]
        linarith [step m]
    exact aux.trans (sub_le_self K (div_nonneg hK (by positivity)))

/-- Section 822, at its sequence level. The hypotheses on A are those
    of the reserve (with the optional positive cut added). -/
theorem sharp_parity (z A : ℕ → ℝ) (c C : ℝ) (h0 : 0 ≤ z 0) (hc : 0 ≤ c)
    (hA : ∀ n, c < A (n+1)) (ha : Tendsto A atTop (𝓝 c))
    (hz : ∀ i : ℕ, |z i| * ((i:ℝ)+1)^2 ≤ C) :
    IsGLB (prices (ratio p) z A) (c^2) ∧ c^2 ∉ prices (ratio p) z A :=
  sharp (ratio p) (fun i => (ratio_mem p hp i).1) (fun i => (ratio_mem p hp i).2)
    z A c h0 hc hA (ratio_limit p hp) ha
    (ratio_charge p hp z (weighted_summable p hp z C hz))

#print axioms weighted_summable
#print axioms sharp_parity

/-- A finitely supported change of the signed normalized primitive. The
    coefficient at order p+2i+1 is b i and the first one must vanish. -/
def vary (p : ℝ) (z b : ℕ → ℝ) (i : ℕ) := z i + (p+2*(i:ℝ)+1)*b i

def polynomialPrices (p : ℝ) (z A : ℕ → ℝ) : Set ℝ :=
  {v | ∃ b : ℕ → ℝ, b 0 = 0 ∧ (∀ᶠ i in atTop, b i = 0) ∧
    (∃ n, vary p z b (n+1) ≤ -A (n+1)) ∧ HasSum (debit (vary p z b) (ratio p)) v}

theorem polynomial_eq (z A : ℕ → ℝ) :
    polynomialPrices p z A = prices (ratio p) z A := by
  ext v
  constructor
  · rintro ⟨b,h0,he,hfail,hs⟩
    refine ⟨vary p z b,by simp [vary,h0],?_,hfail,hs⟩
    filter_upwards [he] with i hi
    simp [vary,hi]
  · rintro ⟨x,h0,he,hfail,hs⟩
    let b := fun i : ℕ => (x i-z i)/(p+2*(i:ℝ)+1)
    have hv : vary p z b = x := by
      funext i
      have hi : 0 ≤ (i:ℝ) := by positivity
      have hd : p+2*(i:ℝ)+1 ≠ 0 := by linarith
      unfold vary b
      rw [mul_div_cancel₀ _ hd]
      ring
    refine ⟨b,by simp [b,h0],?_,by rw [hv]; exact hfail,by rw [hv]; exact hs⟩
    filter_upwards [he] with i hi
    simp [b,hi]

theorem polynomial_sharp (z A : ℕ → ℝ) (c C : ℝ) (h0 : 0 ≤ z 0) (hc : 0 ≤ c)
    (hA : ∀ n, c < A (n+1)) (ha : Tendsto A atTop (𝓝 c))
    (hz : ∀ i : ℕ, |z i| * ((i:ℝ)+1)^2 ≤ C) :
    IsGLB (polynomialPrices p z A) (c^2) ∧ c^2 ∉ polynomialPrices p z A := by
  rw [polynomial_eq p hp z A]
  exact sharp_parity p hp z A c C h0 hc hA ha hz

#print axioms polynomial_eq
#print axioms polynomial_sharp

omit hp in
/-- In the test on w, the same primitive perturbation changes x. The cut u
    stays fixed, so the failure threshold gains exactly u. -/
theorem failure_shift (x w u R b : ℕ → ℝ) (hx : ∀ i, x i = w i + u i) (i : ℕ) :
    vary p x b i ≤ -R i ↔ vary p w b i ≤ -(R i + u i) := by
  unfold vary
  rw [hx]
  constructor <;> intro hi <;> linarith

/-- Both conclusions in Section 822. The decomposition, initial signs, reserve
    bounds and decay are hypotheses on the supplied sequences. -/
theorem both_tests (x w u R : ℕ → ℝ) (c C D : ℝ) (hc : 0 ≤ c)
    (hx : ∀ i, x i = w i + u i) (hu : ∀ i, 0 ≤ u i)
    (hR : ∀ n, c < R (n+1)) (hl : Tendsto R atTop (𝓝 c))
    (hul : Tendsto u atTop (𝓝 0)) (h0 : 0 ≤ x 0)
    (hxq : ∀ i : ℕ, |x i| * ((i:ℝ)+1)^2 ≤ C)
    (hwq : ∀ i : ℕ, |w i| * ((i:ℝ)+1)^2 ≤ D) :
    (IsGLB (polynomialPrices p x R) (c^2) ∧ c^2 ∉ polynomialPrices p x R) ∧
    (0 ≤ w 0 →
      IsGLB (polynomialPrices p w (R+u)) (c^2) ∧ c^2 ∉ polynomialPrices p w (R+u)) ∧
    (∀ b i, vary p x b i ≤ -R i ↔ vary p w b i ≤ -(R+u) i) := by
  refine ⟨polynomial_sharp p hp x R c C h0 hc hR hl hxq, ?_,
    fun b i => failure_shift p x w u R b hx i⟩
  intro hw0
  have ha : Tendsto (R+u) atTop (𝓝 c) := by
    simpa only [add_zero] using hl.add hul
  exact polynomial_sharp p hp w (R+u) c D hw0 hc
    (fun n => (hR n).trans_le (le_add_of_nonneg_right (hu (n+1)))) ha hwq

#print axioms failure_shift
#print axioms both_tests

end
end Filter130.Tail
