import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter91.Joint91

/- Positive gaps D on a ray satisfy the averaged critical three-term equation.
   t j is D (j+1) / D j. No uniform lower bound for D is needed. -/

theorem normalized {a b c x y z : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (eq : a*x-b*y+c*z = 0) :
    y/x-1 = y/x*(c/a*(z/y-1)-(b-a-c)/a) := by
  field_simp
  linarith

theorem propagate {q e t v : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/4)
    (he : -(1/4) < e) (eq : t-1 = t*(q*(v-1)-e)) (ht : 2 ≤ t) : 2 ≤ v := by
  by_contra! h
  have h1 : q*(v-1)-e < 1/2 := by
    linarith only [mul_nonneg hq (show 0 ≤ 2-v by linarith), hs, he]
  linarith only [mul_lt_mul_of_pos_left h1 (show 0 < t by linarith), ht, eq]

theorem noPositiveDoubling (x : ℕ → ℝ) (M : ℝ) (bound : ∀ i, x i ≤ M)
    (step : ∀ i, 0 < x i → 2*x i ≤ x (i+1)) (j : ℕ) : x j ≤ 0 := by
  by_contra! pos
  have lower (n : ℕ) : (n+1 : ℝ)*x j ≤ x (j+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      have h : x j ≤ x (j+n) := by
        linarith only [ih, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) pos.le]
      linarith only [step _ (pos.trans_le h), h, ih]
  obtain ⟨n, hn⟩ := exists_nat_gt (M/x j)
  linarith only [lower n, bound (j+n), (div_lt_iff₀ pos).mp hn, pos]

theorem boundedRatios (D t : ℕ → ℝ) (M : ℝ) (bound : ∀ i, D i ≤ M)
    (hd : ∀ i, 0 < D i) (ratio : ∀ i, D (i+1) = t i * D i)
    (push : ∀ i, 2 ≤ t i → 2 ≤ t (i+1)) (j : ℕ) : t j < 2 := by
  by_contra! h
  have h2 (n : ℕ) : 2 ≤ t (j+n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact push _ ih
  apply (hd j).not_ge
  have h3 := noPositiveDoubling (fun i => D (j+i)) M (fun i => bound _) (by
    intro i _
    change 2*D (j+i) ≤ D (j+i+1)
    rw [ratio]
    exact mul_le_mul_of_nonneg_right (h2 i) (hd _).le) 0
  exact h3

theorem halfContraction {q e t v ε : ℝ} (hq : 0 ≤ q) (hs : q ≤ 1/4)
    (he : |e| ≤ ε) (eq : t-1 = t*(q*(v-1)-e)) (ht : 0 < t) (hu : t < 2) :
    |t-1| ≤ |v-1|/2 + 2*ε := by
  rw [eq, abs_mul, abs_of_pos ht]
  have h0 := mul_le_mul_of_nonneg_left (abs_sub (q*(v-1)) e) ht.le
  rw [abs_mul q, abs_of_nonneg hq] at h0
  have h1 := mul_le_mul_of_nonneg_right hu.le
    (add_nonneg (mul_nonneg hq (abs_nonneg (v-1))) (abs_nonneg e))
  linarith only [h0, h1, he, mul_le_mul_of_nonneg_right hs (abs_nonneg (v-1))]

theorem uniformRatio (D a b c : ℕ → ℝ) {M ε : ℝ}
    (bound : ∀ i, D i ≤ M) (hd : ∀ i, 0 < D i) (ha : ∀ i, 0 < a i)
    (hc : ∀ i, 0 ≤ c i / a i) (small : ∀ i, c i / a i ≤ 1/4)
    (defect : ∀ i, |(b i - a i - c i)/a i| ≤ ε) (he : ε < 1/4)
    (rec : ∀ i, a i*D i - b i*D (i+1) + c i*D (i+2) = 0) (j : ℕ) :
    |D (j+1)/D j - 1| ≤ 4*ε := by
  let t := fun i => D (i+1)/D i
  have ht (i) : 0 < t i := div_pos (hd _) (hd _)
  have hstep (i) : t i - 1 =
      t i*(c i/a i*(t (i+1)-1)-(b i-a i-c i)/a i) :=
    normalized (ha i) (hd i) (hd _) (rec i)
  have hu : ∀ i, t i < 2 := boundedRatios D t M bound hd
    (fun i => (div_mul_cancel₀ _ (hd i).ne').symm) (fun i =>
      propagate (hc i) (small i) (by linarith only [(abs_le.mp (defect i)).1, he]) (hstep i))
  have estimate (i) := halfContraction (hc i) (small i) (defect i) (hstep i) (ht i) (hu i)
  have h := noPositiveDoubling (fun i => |t i - 1| - 4*ε) (1-4*ε) (by
    intro i
    apply sub_le_sub _ le_rfl
    exact abs_le.mpr ⟨by linarith only [ht i], by linarith only [hu i]⟩) (by
    intro i _
    linarith only [estimate i]) j
  change |t j - 1| ≤ 4*ε
  exact sub_nonpos.mp h

/- The same comparison for the exact contraction factor on either side.
   If the coefficient errors scale as u E and v E, the second one
   carries the additional small factor delta from the next ratio. -/

theorem outerStep {s t θ b c r k E δ u v : ℝ}
    (he : 0 ≤ E) (hv : 0 ≤ v)
    (hc : |c-k| ≤ u*E) (hb : |b-r| ≤ v*E) (hd : |1-s| ≤ δ)
    (hr : 0 ≤ r) (half : r ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hp : 0 ≤ θ) (hp' : θ ≤ 1)
    (eq : t * (1 + c + b*(1-s)) = 1)
    (fixed : θ * (1 + k + r*(1-θ)) = 1) :
    |t-θ| ≤ (u+v*δ)*E + |s-θ|/2 := by
  have id : t-θ = -(t*θ)*((c-k)+(b-r)*(1-s)-r*(s-θ)) := by
    have a := congrArg (fun x : ℝ => θ*x) eq
    have f := congrArg (fun x : ℝ => t*x) fixed
    dsimp at a f
    linarith only [a,f]
  have h1 : |(b-r)*(1-s)| ≤ v*E*δ := by
    rw [abs_mul]
    exact mul_le_mul hb hd (abs_nonneg _) (mul_nonneg hv he)
  have h2 : |r*(s-θ)| ≤ (1/2)*|s-θ| := by
    rw [abs_mul, abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_right half (abs_nonneg _)
  rw [id, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg ht hp)]
  have hl : t*θ ≤ 1 := mul_le_one₀ ht' hp hp'
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hl)
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add (abs_add_le _ _) h2)
  linarith only [h1,hc]

theorem outerBound (t E : ℕ → ℝ) {θ A : ℝ}
    (ha : 0 ≤ A) (hp : 0 ≤ θ) (hp' : θ ≤ 1)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1)
    (he : ∀ i, 0 ≤ E i) (dec : ∀ i, E (i+1) ≤ E i)
    (step : ∀ i, |t i-θ| ≤ A*E i + |t (i+1)-θ|/2)
    (j : ℕ) : |t j-θ| ≤ 2*A*E j := by
  apply sub_nonpos.mp
  apply noPositiveDoubling (fun i => |t i-θ| - 2*A*E i) 1 _ _ j
  · intro i
    have h : |t i-θ| ≤ 1 := abs_le.mpr
      ⟨by linarith only [ht i,hp'], by linarith only [ht' i,hp]⟩
    linarith only [h,mul_nonneg ha (he i)]
  · intro i _
    linarith only [step i, mul_le_mul_of_nonneg_left (dec i) ha]

theorem contractionIdentity {s r c : ℝ} (hs : 0 < s)
    (fixed : s * (1+c+r*(1-s)) = 1) :
    c = (1-s)*(s⁻¹-r) := by
  field_simp
  linarith only [fixed]

theorem coefficientIdentity {r k : ℝ} (hr : 0 ≤ r) (h : r < 1) :
    (1+r)^2 * k / (1-r^2) = (1+r)/(1-r)*k := by
  rw [show 1-r^2 = (1-r)*(1+r) by ring]
  have : 0 < 1-r := by linarith
  field_simp


#print axioms normalized
#print axioms propagate
#print axioms noPositiveDoubling
#print axioms boundedRatios
#print axioms halfContraction
#print axioms uniformRatio
#print axioms outerStep
#print axioms outerBound
#print axioms contractionIdentity
#print axioms coefficientIdentity

end Filter91.Joint91
end
