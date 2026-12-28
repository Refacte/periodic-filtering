import Hankel129

/- Nested angular margin estimates and the same-degree threshold test.
The real polynomial quotients below include 1 as an extra candidate. Their
infimum consequently gives the prescribed empty-set convention as well.
The shifted test is proved directly at the requested threshold, including
singular moment matrices. -/

open Polynomial Filter Matrix Filter129.Hankel

namespace Filter129.Upper
noncomputable section

variable {a : ℕ → ℝ}

def shifted (a : ℕ → ℝ) (d : ℕ) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  matrix a d 1 - t • matrix a d 0

theorem shifted_entry (a : ℕ → ℝ) (d : ℕ) (t : ℝ) (i j : Fin d) :
    shifted a d t i j = moment a (i.val+j.val+1)-t*moment a (i.val+j.val) := by
  simp [shifted,matrix]

theorem shifted_form (a : ℕ → ℝ) (d : ℕ) (t : ℝ) (b : ℕ → ℝ) :
    let v : Fin d → ℝ := fun i => b i.val
    star v ⬝ᵥ (shifted a d t *ᵥ v) = form a d 1 b - t*form a d 0 b := by
  dsimp only
  rw [shifted,sub_mulVec,dotProduct_sub,matrix_form,smul_mulVec,
    dotProduct_smul,matrix_form,smul_eq_mul]

theorem shifted_iff (a : ℕ → ℝ) (d : ℕ) (t : ℝ) :
    (shifted a d t).PosSemidef ↔ ∀ b, t*form a d 0 b ≤ form a d 1 b := by
  constructor
  · intro h b
    have ht := h.dotProduct_mulVec_nonneg (fun i => b i.val)
    rw [shifted_form] at ht
    exact sub_nonneg.mp ht
  intro h
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp [shifted,matrix,Nat.add_comm i.val j.val]
  intro v
  obtain ⟨b,rfl⟩ := represent v
  rw [shifted_form]
  exact sub_nonneg.mpr (h b)

theorem charge_relation (a : ℕ → ℝ) (f : ℝ → ℝ) (i : ℕ) :
    charge a 1 f i = (1+a i)*charge a 0 f i := by
  unfold charge
  ring

theorem charge_pos (a : ℕ → ℝ) (f : ℝ → ℝ) (i : ℕ) :
    0 ≤ charge a 0 f i := by
  unfold charge
  rw [pow_zero,mul_one]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem localized (hs : Summable fun i => (a i)^2)
    {t : ℝ} (h : ∀ i, t ≤ 1+a i) (d : ℕ) : (shifted a d t).PosSemidef := by
  apply (shifted_iff _ _ _).mpr
  intro b
  obtain ⟨h0,g0⟩ := gram hs d 0 b
  obtain ⟨h1,g1⟩ := gram hs d 1 b
  rw [← g0,← g1,← tsum_mul_left]
  apply (h0.mul_left t).tsum_le_tsum _ h1
  intro i
  rw [charge_relation]
  exact mul_le_mul_of_nonneg_right (h i) (charge_pos _ _ _)

theorem range_bound (hs : Summable fun i => (a i)^2) :
    BddBelow (Set.range fun i => 1+a i) := by
  refine ⟨-(2+∑' j, (a j)^2),?_⟩
  rintro _ ⟨i,rfl⟩
  exact (abs_le.mp (bounded hs i)).1

theorem below_atom (hs : Summable fun i => (a i)^2) (i : ℕ) :
    sInf (Set.range fun j => 1+a j) ≤ 1+a i :=
  csInf_le (range_bound hs) ⟨i,rfl⟩

theorem below_one (hs : Summable fun i => (a i)^2) :
    sInf (Set.range fun j => 1+a j) ≤ 1 := by
  let L := sInf (Set.range fun j => 1+a j)
  change L ≤ 1
  by_contra! h
  obtain ⟨i,hi⟩ := (hs.tendsto_atTop_zero.eventually
    (gt_mem_nhds (sq_pos_of_pos (sub_pos.mpr h)))).exists
  change (a i)^2 < (L-1)^2 at hi
  have ht : L ≤ 1+a i := below_atom hs i
  exact not_le_of_gt hi (pow_le_pow_left₀ (by linarith) (by linarith) 2)

def energy (a : ℕ → ℝ) (k : ℕ) (p : ℝ[X]) : ℝ :=
  ∑' i, (a i)^2 * (1+a i)^k * (p.eval (1+a i))^2

theorem energy_sum (hs : Summable fun i => (a i)^2) (k : ℕ) (p : ℝ[X]) :
    Summable (charge a k (fun x => p.eval x)) := by
  have h : (fun x => p.eval x) = poly (p.natDegree+1) p.coeff :=
    funext (fun x => Polynomial.eval_eq_sum_range x)
  rw [h]
  exact (gram hs _ _ _).1

theorem energy_form (hs : Summable fun i => (a i)^2) (k : ℕ)
    {p : ℝ[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    energy a k p = form a (d+1) k p.coeff := by
  have h : (fun x => p.eval x) = poly (d+1) p.coeff :=
    funext (fun x => Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp) x)
  change (∑' i, charge a k (fun x => p.eval x) i) = _
  rw [h,(gram hs _ _ _).2]

theorem energy_nonneg (a : ℕ → ℝ) (p : ℝ[X]) : 0 ≤ energy a 0 p :=
  tsum_nonneg (fun i => charge_pos a (fun x => p.eval x) i)

theorem energy_ne (hs : Summable fun i => (a i)^2) (p : ℝ[X])
    (t : ℝ) (ht : energy a 1 p < t*energy a 0 p) : 0 < energy a 0 p := by
  by_contra! h
  have he := le_antisymm h (energy_nonneg a p)
  have h1 : energy a 1 p = 0 := by
    change (∑' i, charge a 1 (fun x => p.eval x) i) = 0
    refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans (by simp)
    intro i
    have hh := (energy_sum hs 0 p).le_tsum i (fun j _ => charge_pos _ _ _)
    have h0 : charge a 0 (fun x => p.eval x) i = 0 :=
      le_antisymm (hh.trans h) (charge_pos _ _ _)
    rw [charge_relation,h0,mul_zero]
  rw [h1,he,mul_zero] at ht
  exact lt_irrefl _ ht

def candidates (a : ℕ → ℝ) (d : ℕ) : Set ℝ :=
  insert 1 {x | ∃ p : ℝ[X], p.natDegree ≤ d ∧ 0 < energy a 0 p ∧
      x = energy a 1 p / energy a 0 p}

def upper (a : ℕ → ℝ) (d : ℕ) : ℝ := sInf (candidates a d)

theorem one_mem (a : ℕ → ℝ) (d : ℕ) : (1:ℝ) ∈ candidates a d := Set.mem_insert _ _

theorem candidate_bound (hs : Summable fun i => (a i)^2) (d : ℕ) :
    sInf (Set.range fun j => 1+a j) ∈ lowerBounds (candidates a d) := by
  rintro _ (rfl | ⟨p,hp,hpos,rfl⟩)
  · exact below_one hs
  apply (le_div_iff₀ hpos).mpr
  rw [energy_form hs 1 hp,energy_form hs 0 hp]
  exact (shifted_iff _ _ _).mp (localized hs (below_atom hs) (d+1)) p.coeff

theorem candidate_bdd (hs : Summable fun i => (a i)^2) (d : ℕ) :
    BddBelow (candidates a d) := ⟨_, candidate_bound hs d⟩

theorem upper_bounds (hs : Summable fun i => (a i)^2) (d : ℕ) :
    sInf (Set.range fun i => 1+a i) ≤ upper a d ∧ upper a d ≤ 1 :=
  ⟨le_csInf ⟨_,one_mem a d⟩ (candidate_bound hs d),
    csInf_le (candidate_bdd hs d) (one_mem a d)⟩

theorem upper_nested (hs : Summable fun i => (a i)^2) : Antitone (upper a) := by
  intro d e h
  apply le_csInf ⟨_,one_mem a d⟩
  intro x hx
  apply csInf_le (candidate_bdd hs e)
  rcases hx with rfl | ⟨p,hp,hpos,rfl⟩
  · exact one_mem _ _
  exact Set.mem_insert_of_mem _ ⟨p,hp.trans h,hpos,rfl⟩

def polynomial (d : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range (d+1), C (b i) * X^i

theorem coef_degree (d : ℕ) (b : ℕ → ℝ) :
    (polynomial d b).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

theorem coef_form (hs : Summable fun i => (a i)^2) (k d : ℕ) (b : ℕ → ℝ) :
    energy a k (polynomial d b) = form a (d+1) k b := by
  have he : (fun x => (polynomial d b).eval x) = poly (d+1) b := by
    funext x
    simp [polynomial,poly,eval_finset_sum]
  change (∑' i, charge a k (fun x => (polynomial d b).eval x) i) = _
  rw [he,(gram hs _ _ _).2]

/-- The upper margin is the threshold of positivity of the shifted form. -/
theorem upper_iff (hs : Summable fun i => (a i)^2) (d : ℕ) (t : ℝ) :
    t ≤ upper a d ↔ t ≤ 1 ∧ (shifted a (d+1) t).PosSemidef := by
  constructor
  · intro h
    refine ⟨h.trans (upper_bounds hs d).2, (shifted_iff _ _ _).mpr fun b => ?_⟩
    rw [← coef_form hs,← coef_form hs]
    by_contra! ht
    have hp := energy_ne hs (polynomial d b) t ht
    have hm : energy a 1 (polynomial d b) / energy a 0 (polynomial d b) ∈
        candidates a d := Or.inr ⟨_,coef_degree d b,hp,rfl⟩
    apply not_lt_of_ge (h.trans (csInf_le (candidate_bdd hs d) hm))
    exact (div_lt_iff₀ hp).mpr ht
  rintro ⟨ht,h⟩
  apply le_csInf ⟨_,one_mem a d⟩
  rintro x (rfl | ⟨p,hp,hpos,rfl⟩)
  · exact ht
  apply (le_div_iff₀ hpos).mpr
  rw [energy_form hs 1 hp,energy_form hs 0 hp]
  exact (shifted_iff _ _ _).mp h p.coeff

/-- A geometric polynomial makes the shifted first moment strictly
negative as soon as one nontrivial atom is to the left of t. -/
theorem witness (hs : Summable fun i => (a i)^2)
    (t : ℝ) (ht : t ≤ 1) (j : ℕ) (hj : 1+a j < t) :
    ∃ d : ℕ, ¬(shifted a (d+1) t).PosSemidef := by
  let M := 2+∑' i, (a i)^2
  let B := (∑' i, (a i)^2) * (M-t)
  have hw : 0 < M-t := by
    have h1 : 0 ≤ ∑' i, (a i)^2 := tsum_nonneg (fun i => sq_nonneg _)
    unfold M
    linarith
  have hu : ∀ i, 1+a i ≤ M := fun i => (le_abs_self _).trans (bounded hs i)
  let r := (M-(1+a j))/(M-t)
  have hr : 1 < r := (one_lt_div hw).mpr (by linarith)
  have hp : 1 < r^2 := by nlinarith
  have ha : 0 < (a j)^2 * (t-(1+a j)) :=
    mul_pos (sq_pos_of_neg (by linarith)) (sub_pos.mpr hj)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B / ((a j)^2 * (t-(1+a j)))) hp
  obtain ⟨b,he⟩ := comparison_coeff M t n
  let g := fun i => charge a 1 (poly (n+1) b) i - t * charge a 0 (poly (n+1) b) i
  have hg : ∀ i, g i = (a i)^2 * ((1+a i)-t) * (((M-(1+a i))/(M-t))^n)^2 := by
    intro i
    unfold g charge
    rw [he]
    ring
  have hb : ∀ i, g i ≤ (a i)^2*(M-t) := by
    intro i
    rw [hg,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases le_total (1+a i) t with hi|hi
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi)
        (sq_nonneg _)).trans hw.le
    apply le_trans _ (show (1+a i)-t ≤ M-t by linarith [hu i])
    apply mul_le_of_le_one_right (sub_nonneg.mpr hi)
    have h0 := div_nonneg (sub_nonneg.mpr (hu i)) hw.le
    have h1 := (div_le_one hw).mpr (sub_le_sub_left hi M)
    exact pow_le_one₀ (pow_nonneg h0 n) (pow_le_one₀ h0 h1)
  have hforce : B < (a j)^2*(M-t) - g j := by
    have h := (div_lt_iff₀ ha).mp hn
    rw [hg,← pow_mul,mul_comm n,pow_mul]
    apply h.trans_le
    unfold r
    nlinarith only [mul_nonneg (sq_nonneg (a j)) hw.le]
  have hf := hs.mul_right (M-t)
  obtain ⟨hc,hc'⟩ := gram hs (n+1) 1 b
  obtain ⟨hd,hd'⟩ := gram hs (n+1) 0 b
  have htotal := (hf.sub (hc.sub (hd.mul_left t))).le_tsum j
    (fun i _ => sub_nonneg.mpr (hb i))
  have hbad := hforce.trans_le htotal
  rw [hf.tsum_sub (hc.sub (hd.mul_left t)),hc.tsum_sub (hd.mul_left t),
    tsum_mul_right,tsum_mul_left,hc',hd'] at hbad
  refine ⟨n,fun h => ?_⟩
  unfold B at hbad
  linarith [(shifted_iff _ _ _).mp h b]

theorem upper_limit (hs : Summable fun i => (a i)^2) :
    Tendsto (upper a) atTop (nhds (sInf (Set.range fun i => 1+a i))) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    exact Eventually.of_forall (fun d => ht.trans_le (upper_bounds hs d).1)
  intro t ht
  rcases lt_or_ge 1 t with h|h
  · exact Eventually.of_forall (fun d => (upper_bounds hs d).2.trans_lt h)
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) ht
  obtain ⟨n,hn⟩ := witness hs t h j hj
  have he : upper a n < t := lt_of_not_ge (fun hh => hn ((upper_iff hs n t).mp hh).2)
  exact (eventually_ge_atTop n).mono (fun _ hd => (upper_nested hs hd).trans_lt he)

/-- Both nested bounds in Theorem 285, with the minimum justified. -/
theorem nested_margins (hs : Summable fun i => (a i)^2) :
    (∀ d, IsLeast (feasible a d) (sInf (feasible a d))) ∧
    Monotone (fun d => sInf (feasible a d)) ∧ Antitone (upper a) ∧
    (∀ d, sInf (feasible a d) ≤ sInf (Set.range fun i => 1+a i) ∧
           sInf (Set.range fun i => 1+a i) ≤ upper a d) ∧
    Tendsto (fun d => sInf (feasible a d)) atTop (nhds (sInf (Set.range fun i => 1+a i))) ∧
    Tendsto (upper a) atTop (nhds (sInf (Set.range fun i => 1+a i))) :=
  ⟨feasible_min hs,lower_nested hs,upper_nested hs,
    (fun d => ⟨lower_le hs d,(upper_bounds hs d).1⟩),lower_limit hs,upper_limit hs⟩

/-- Multiplication by X-z increases the quadratic cost by at least the
squared distance from z to t if Re z ≤ t. -/
theorem discard_at (hs : Summable fun i => (a i)^2)
    {p : ℂ[X]} {d : ℕ} {t : ℝ} (hp : p.natDegree < d)
    (hl : (shifted a d t).PosSemidef) (z : ℂ) (hz : z.re ≤ t) :
    Complex.normSq ((t:ℂ)-z) * (∑' i, cost a 0 p i) ≤
      ∑' i, cost a 0 ((X-C z)*p) i := by
  have h0 := cost_summable hs 0 p
  have h1 := cost_summable hs 1 p
  have h2 := cost_summable hs 0 ((X-C z)*p)
  have ht : 0 ≤ (∑' i, cost a 1 p i) - t * (∑' i, cost a 0 p i) := by
    rw [(complex_gram hs hp 1).2,(complex_gram hs hp 0).2,mul_add]
    apply sub_nonneg.mpr
    exact add_le_add ((shifted_iff _ _ _).mp hl _) ((shifted_iff _ _ _).mp hl _)
  have hm := mul_nonneg (show 0 ≤ 2*(t-z.re) by linarith) ht
  let u := Complex.normSq ((t:ℂ)-z)
  let v := 2*(t-z.re)
  have hle : ∀ i, u * cost a 0 p i + v * (cost a 1 p i - t * cost a 0 p i) ≤
      cost a 0 ((X-C z)*p) i := by
    intro i
    have hpos := mul_nonneg
      (mul_nonneg (sq_nonneg (a i)) (sq_nonneg (1+a i-t)))
      (Complex.normSq_nonneg (p.eval ((1+a i:ℝ):ℂ)))
    unfold u v cost value
    rw [eval_mul,eval_sub,eval_X,eval_C,map_mul]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im] at hpos ⊢
    linarith only [hpos]
  have hb := ((h0.mul_left u).add ((h1.sub (h0.mul_left t)).mul_left v)).tsum_le_tsum hle h2
  rw [(h0.mul_left u).tsum_add ((h1.sub (h0.mul_left t)).mul_left v),
      tsum_mul_left,tsum_mul_left,h1.tsum_sub (h0.mul_left t),tsum_mul_left] at hb
  exact (le_add_of_nonneg_right hm).trans hb

theorem product_left_of {x t : ℝ} (hx : x ≤ t) (s : Multiset ℂ)
    (h : ∀ z ∈ s, t ≤ z.re) :
    value ((s.map (fun z => X-C z)).prod) t ≤ value ((s.map (fun z => X-C z)).prod) x := by
  induction s using Multiset.induction_on with
  | empty => simp [value]
  | @cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    have ht := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    have hz' : Complex.normSq ((t:ℂ)-z) ≤ Complex.normSq ((x:ℂ)-z) := by
      simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.ofReal_re,Complex.ofReal_im]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz)]
    simp only [value,Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C,map_mul]
    exact mul_le_mul hz' ht (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem right_of {x t : ℝ} (hx : x ≤ t) (p : ℂ[X])
    (h : ∀ z ∈ p.roots, t ≤ z.re) : value p t ≤ value p x := by
  have ht := product_left_of hx p.roots h
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  conv_rhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  simp only [value,eval_mul,eval_C,map_mul]
  exact mul_le_mul_of_nonneg_left ht (Complex.normSq_nonneg _)

theorem complex_pin (hs : Summable fun i => (a i)^2)
    {d : ℕ} {x : ℝ} (hx : (testAt a d x).PosSemidef)
    (p : ℂ[X]) (hp : p.natDegree ≤ d) :
    (1-x)^2 * value p x ≤ ∑' i, cost a 0 p i := by
  have he := Nat.lt_succ_of_le hp
  rw [(complex_gram hs he 0).2]
  let r := fun j => (p.coeff j).re
  let s := fun j => (p.coeff j).im
  have hv : value p x = (poly (d+1) r x)^2 + (poly (d+1) s x)^2 := by
    unfold value poly r s
    rw [Complex.normSq_apply,Polynomial.eval_eq_sum_range' he,
      Complex.re_sum,Complex.im_sum]
    simp_rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
    ring
  rw [hv,mul_add]
  exact add_le_add ((test_iff a d x).mp hx r) ((test_iff a d x).mp hx s)

/-- Under the shifted positivity assumption, feasibility at x implies
the same evaluation inequality at every t between x and the shift. -/
theorem pin_advance (hs : Summable fun i => (a i)^2)
    {d : ℕ} {x t : ℝ} (hx : (testAt a d x).PosSemidef)
    (hxt : x ≤ t) (ht : t ≤ 1) (hl : (shifted a d t).PosSemidef)
    (p : ℂ[X]) (hd : p.natDegree ≤ d) :
    (1-t)^2 * value p t ≤ ∑' i, cost a 0 p i := by
  suffices aux : ∀ n : ℕ, ∀ q : ℂ[X], q.natDegree = n → n ≤ d →
      (1-t)^2 * value q t ≤ ∑' i, cost a 0 q i from aux _ p rfl hd
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq hnd
    by_cases hr : ∀ z ∈ q.roots, t ≤ z.re
    · apply le_trans _ (complex_pin hs hx q (hq.le.trans hnd))
      exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr ht)
        (sub_le_sub_left hxt _) 2) (right_of hxt q hr)
        (Complex.normSq_nonneg _) (sq_nonneg _)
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
    rw [show value ((X-C z)*r) t = Complex.normSq ((t:ℂ)-z) * value r t by
      simp [value],mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hr' (Complex.normSq_nonneg _)).trans
      (discard_at hs hrd hl z hneg.le)

theorem propagate_feasible (hs : Summable fun i => (a i)^2)
    {d : ℕ} {x t : ℝ} (hx : (testAt a d x).PosSemidef)
    (hxt : x ≤ t) (ht : t ≤ 1) (hl : (shifted a d t).PosSemidef) :
    (testAt a d t).PosSemidef := by
  apply (test_iff _ _ _).mpr
  intro b
  have he := pin_advance hs hx hxt ht hl (lift d b) (lifted_degree d b)
  rw [lifted_value] at he
  have hh : cost a 0 (lift d b) = charge a 0 (poly (d+1) b) := by
    funext j
    unfold charge cost
    rw [lifted_value]
  rw [hh,(gram hs _ _ _).2] at he
  exact he

/-- The exact threshold test at the same degree, without any invertibility
or nonvanishing determinant assumption on the Hankel matrices. -/
theorem same_degree (hs : Summable fun i => (a i)^2) (d : ℕ)
    (t : ℝ) (ht : t ≤ 1) :
    t < sInf (feasible a d) ↔
      (shifted a d t).PosSemidef ∧ ¬(testAt a d t).PosSemidef := by
  constructor
  · intro h
    refine ⟨localized hs (fun i =>
      (h.le.trans (lower_le hs d)).trans (below_atom hs i)) d, fun he => ?_⟩
    exact not_le_of_gt h ((feasible_min hs d).2 (show t ∈ feasible a d from ⟨ht,he⟩))
  rintro ⟨hl,hf⟩
  by_contra! h
  exact hf (propagate_feasible hs (feasible_min hs d).1.2 h ht hl)

/-- Uncapped polynomial quotients, with exactly the strict denominator
condition in the paper. -/
def quotients (a : ℕ → ℝ) (d : ℕ) : Set ℝ :=
  {x | ∃ p : ℝ[X], p.natDegree ≤ d ∧ 0 < energy a 0 p ∧
    x = energy a 1 p / energy a 0 p}

theorem upper_formula (hs : Summable fun i => (a i)^2) (d : ℕ) :
    ((quotients a d).Nonempty → upper a d = min 1 (sInf (quotients a d))) ∧
    (quotients a d = ∅ → upper a d = 1) := by
  have hin : quotients a d ⊆ candidates a d := fun _ hx => Or.inr hx
  constructor
  · intro h
    have hb : BddBelow (quotients a d) := (candidate_bdd hs d).mono hin
    apply le_antisymm
    · refine le_min (upper_bounds hs d).2 (le_csInf h ?_)
      intro x hx
      exact csInf_le (candidate_bdd hs d) (hin hx)
    apply le_csInf ⟨_,one_mem a d⟩
    rintro x (rfl | hx)
    · exact min_le_left _ _
    exact (min_le_right _ _).trans (csInf_le hb hx)
  intro h
  change sInf (insert 1 (quotients a d)) = 1
  simp [h]

def powers (d : ℕ) (t : ℝ) : Fin (d+1) → ℝ := fun j => t^j.val

theorem testAt_formula (a : ℕ → ℝ) (d : ℕ) (t : ℝ) :
    testAt a d t = matrix a (d+1) 0 -
      ((1-t)^2) • vecMulVec (powers d t) (powers d t) := by
  ext i j
  simp only [testAt,Matrix.sub_apply,Matrix.smul_apply,vecMulVec_apply,
    smul_eq_mul,powers,weightedAtom]
  ring

theorem same_degree_explicit (hs : Summable fun i => (a i)^2) (d : ℕ)
    (t : ℝ) (ht : t ≤ 1) :
    t < sInf (feasible a d) ↔
      (matrix a d 1 - t • matrix a d 0).PosSemidef ∧
      ¬(matrix a (d+1) 0 -
        ((1-t)^2) • vecMulVec (powers d t) (powers d t)).PosSemidef := by
  rw [← testAt_formula]
  exact same_degree hs d t ht

/-- At one fixed degree, the feasible points up to the preceding upper
bound form exactly the closed interval from the lower bound to that
upper bound. There may be further components above the interval. -/
theorem feasible_interval (hs : Summable fun i => (a i)^2) (d : ℕ) :
    feasible a (d+1) ∩ Set.Iic (upper a d) =
       Set.Icc (sInf (feasible a (d+1))) (upper a d) := by
  ext t
  constructor
  · rintro ⟨hf,ht⟩
    exact ⟨(feasible_min hs (d+1)).2 hf,ht⟩
  rintro ⟨hl,ht⟩
  obtain ⟨h1,hp⟩ := (upper_iff hs d t).mp ht
  exact ⟨⟨h1,propagate_feasible hs (feasible_min hs (d+1)).1.2 hl h1 hp⟩,ht⟩

theorem upper_feasible (hs : Summable fun i => (a i)^2) (d : ℕ) :
    upper a d ∈ feasible a (d+1) := by
  have hh := (lower_le hs (d+1)).trans (upper_bounds hs d).1
  have hm : upper a d ∈ Set.Icc (sInf (feasible a (d+1))) (upper a d) := ⟨hh,le_rfl⟩
  rw [← feasible_interval hs d] at hm
  exact hm.1

/-- At every threshold up to 1 the two strict alternatives have finite
certificates. Equality is characterized by both forms being positive
semidefinite at all positive degrees. -/
theorem threshold_trichotomy (hs : Summable fun i => (a i)^2)
    (t : ℝ) (ht : t ≤ 1) :
    let L := sInf (Set.range fun i => 1+a i)
    (t < L ↔ ∃ d : ℕ, 1 ≤ d ∧ (shifted a d t).PosSemidef ∧
      ¬(testAt a d t).PosSemidef) ∧
    (L < t ↔ ∃ d : ℕ, 1 ≤ d ∧ ¬(shifted a d t).PosSemidef) ∧
    (L = t ↔ ∀ d : ℕ, 1 ≤ d → (shifted a d t).PosSemidef ∧
      (testAt a d t).PosSemidef) := by
  let L := sInf (Set.range fun i => 1+a i)
  have hpos : t < L ↔ ∃ d : ℕ, 1 ≤ d ∧ (shifted a d t).PosSemidef ∧
      ¬(testAt a d t).PosSemidef := by
    constructor
    · intro he
      obtain ⟨d,hd,hf⟩ := ((eventually_ge_atTop 1).and
        ((lower_limit hs).eventually (lt_mem_nhds he))).exists
      exact ⟨d,hd,(same_degree hs d t ht).mp hf⟩
    rintro ⟨d,_,hf⟩
    exact ((same_degree hs d t ht).mpr hf).trans_le (lower_le hs d)
  have hneg : L < t ↔ ∃ d : ℕ, 1 ≤ d ∧ ¬(shifted a d t).PosSemidef := by
    constructor
    · intro he
      obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) he
      obtain ⟨d,hd⟩ := witness hs t ht j hj
      exact ⟨d+1,by omega,hd⟩
    rintro ⟨d,_,hd⟩
    by_contra! h
    exact hd (localized hs (fun i => h.trans (below_atom hs i)) d)
  refine ⟨hpos,hneg,?_⟩
  constructor
  · intro he d hd
    have hf : (shifted a d t).PosSemidef :=
      localized hs (fun i => he.ge.trans (below_atom hs i)) d
    refine ⟨hf,?_⟩
    by_contra bad
    exact not_lt_of_ge he.le (hpos.mpr ⟨d,hd,hf,bad⟩)
  intro h
  apply le_antisymm
  · by_contra! he
    obtain ⟨d,hd,_,hn⟩ := hpos.mp he
    exact hn (h d hd).2
  by_contra! he
  obtain ⟨d,hd,hn⟩ := hneg.mp he
  exact hn (h d hd).1

end
#print axioms shifted_entry
#print axioms shifted_form
#print axioms shifted_iff
#print axioms charge_relation
#print axioms charge_pos
#print axioms localized
#print axioms range_bound
#print axioms below_atom
#print axioms below_one
#print axioms energy_sum
#print axioms energy_form
#print axioms energy_nonneg
#print axioms energy_ne
#print axioms one_mem
#print axioms candidate_bound
#print axioms candidate_bdd
#print axioms upper_bounds
#print axioms upper_nested
#print axioms coef_degree
#print axioms coef_form
#print axioms upper_iff
#print axioms witness
#print axioms upper_limit
#print axioms nested_margins
#print axioms discard_at
#print axioms product_left_of
#print axioms right_of
#print axioms complex_pin
#print axioms pin_advance
#print axioms propagate_feasible
#print axioms same_degree
#print axioms upper_formula
#print axioms testAt_formula
#print axioms same_degree_explicit
#print axioms feasible_interval
#print axioms upper_feasible
#print axioms threshold_trichotomy
end Filter129.Upper

