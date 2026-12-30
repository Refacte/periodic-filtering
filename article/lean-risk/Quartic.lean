import Assemble

open Periodic.Grid Periodic.Shell Periodic.Assemble
namespace Periodic.Quartic
noncomputable section

/-- A starting estimate obtained from chord interpolation. The path
paying the allowance is the cell mass times an absolute constant. -/
structure Chord (d : Data) (k : ℕ) (R : ℝ) where
  mass : Path
  finite : Summable mass
  allowance : rest mass k ≤ 64*R
  nn : ∀ (x : Path) j, 0 ≤ row d x j
  chord : ∀ (x : Path) j, k ≤ j →
    |x j| + |ideal d j| ≤ 4*row d x j + mass j

variable {d p : Data} {k : ℕ} {R D eps c C A E : ℝ} {x a o : Path}

theorem start (h : Chord d k R) (b : Bounds d k c C E)
    (hx : Summable x) : Z d x k ≤ 4 * cost d x + 64*R := by
  have hx' := b.sums _ hx
  have hz : ∀ i, z d x (i+k) ≤ 4 * row d x (i+k) + h.mass (i+k) := by
    intro i
    exact (Local.phi_abs _ _).trans ((abs_sub _ _).trans (h.chord x _ (by omega)))
  have f := shift hx' k
  have v := (shift (sum_z d hx) k).tsum_le_tsum hz
    ((f.mul_left 4).add (shift h.finite k))
  rw [(f.mul_left 4).tsum_add (shift h.finite k),tsum_mul_left] at v
  have w := drop hx' (h.nn x) (Nat.zero_le k)
  have r := h.allowance
  unfold rest at w r
  simp only [Nat.add_zero] at w
  unfold Z rest cost
  linarith

def budget (R eps : ℝ) (k : ℕ) := R/(k:ℝ)^4 + eps
def localization (c A : ℝ) := 136 + (4*A+1)/c
def upper (c C A : ℝ) := 2 + 4*A + 6*C*(5*localization c A + 2*A)

theorem localize (h : Chord d k R) (b : Bounds d k c C (A*budget R eps k))
    (hx : Summable x) (hR : 0 ≤ R) (he : 0 ≤ eps) (hA : 0 ≤ A) (hk : 1 ≤ k)
    (decay : (k:ℝ)^4 * factor c C ^ k ≤ 1)
    (value : cost d x ≤ 17*R + budget R eps k)
    (opt : ∀ m, k ≤ m → m+2 ≤ 3*k →
      cost d x ≤ cost d (join (m+2) x (ideal d)) + budget R eps k) :
    Z d x (3*k) ≤ localization c A * budget R eps k := by
  have hv := start h b hx
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk4 : 1 ≤ (k:ℝ)^4 := one_le_pow₀ hk'
  have hu : 0 ≤ budget R eps k := add_nonneg (by positivity) he
  have hfac : 0 ≤ factor c C := by
    have := b.small
    have := b.big
    unfold factor
    positivity
  have hle : factor c C ^ k ≤ 1 := le_trans
    (le_mul_of_one_le_left (pow_nonneg hfac k) hk4) decay
  have hf : factor c C ^ k * R ≤ budget R eps k := by
    refine le_trans ?_ (le_add_of_nonneg_right he)
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right decay hR]
  have w := contract b hx (a:=132*R+4*budget R eps k) (by linarith)
    (by positivity : 0 ≤ 4*(A*budget R eps k)+budget R eps k) opt
  apply w.trans
  rw [show (4*(A*budget R eps k)+budget R eps k)/c = (4*A+1)/c*budget R eps k by ring]
  unfold localization
  linarith only [hf,mul_le_mul_of_nonneg_right hle hu]

def admits (N : ℕ) (x : Path) := x 0 = 0 ∧ ∀ i ≥ N, x i = 0

theorem pref_cut {m n : ℕ} (h0 : o 0 = 0) (hx : admits n x) (hm : m ≤ n) :
    admits n (join m o x) := by
  refine ⟨by simp only [join]; split <;> simp [h0,hx.1],?_⟩
  intro i hi
  simp only [join,if_neg (by omega : ¬i < m),hx.2 i hi]

theorem pref_ideal {m n : ℕ} (hx : x 0 = 0) (hm : 0 < m)
    (hmn : m ≤ n) (hp : ∀ i ≥ n, p.density i = 0) :
    admits n (join m x (ideal p)) := by
  refine ⟨by simp [join,hm,hx],?_⟩
  intro i hi
  simp [join,show ¬i < m by omega,ideal,hp i hi]

/-- Global variational data. The clipped minimum is only needed as
a lower bound on trial costs and via a single nearly optimal trial.
No attaining half-line optimizer is assumed. -/
structure Problems (p d : Data) (k : ℕ) (D R : ℝ) where
  pos : 0 ≤ R
  width : d.width ≤ D
  same : d.width = p.width
  base : ℝ
  cheap : base ≤ 17 * R
  clip : ∀ v, admits (5*k) v → base ≤ cost p v
  last : ∀ i ≥ 5*k, p.density i = 0
  floor : ∀ v : Path, Summable v → v 0 = 0 → R ≤ cost d v
  approx : ∃ v : Path, Summable v ∧ v 0 = 0 ∧ cost d v ≤ R + R/(k:ℝ)^4
  moments : ∀ v : Path, Summable v →
    Summable (Moments.weights p.hats v) ∧ Summable (Moments.weights d.hats v)
  cells : ∀ j < 4*k, d.cell j = p.cell j
  hats : ∀ j < 4*k, d.hats j = p.hats j
  minor : ∀ j, p.density j ≤ d.density j
  prefixChord : Chord p k R
  fullChord : Chord d k R

theorem trial_lower (u : Problems p d k D R) (ha : Summable a) (hz : a 0 = 0) :
    R ≤ trueCost d a D := by
  have hv := u.floor a ha hz
  have ht : 0 ≤ toll d a := tsum_nonneg fun _ => (Risk.loss_bounds _).1
  exact hv.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr u.width) ht))

theorem comparison (u : Problems p d k D R) (hk : 3 ≤ k)
    (bp : Bounds p k c C (A*budget R eps k))
    (bd : Bounds d k c C (A*budget R eps k))
    (decay : (k:ℝ)^4 * factor c C ^ k ≤ 1) (he : 0 ≤ eps) (hA : 0 ≤ A)
    (hx : Summable x) (ad : admits (5*k) x) (hex : trueCost p x D ≤ u.base + eps)
    (ha : Summable a) (same : ∀ j ≤ 4*k, a j = x j)
    (taps : ∀ j, Moments.weights p.hats x j ≤ Moments.weights d.hats a j)
    (cap : ∃ f : Path, Summable (fun j => |f j|) ∧
       (∀ j, deviation d a j = deviation p x j + f j) ∧
       (∑' j, |f j|) ≤ A*budget R eps k) :
    0 ≤ trueCost d a D - R ∧ trueCost d a D - R ≤ upper c C A * budget R eps k := by
  have hR := u.pos
  have hu : eps ≤ budget R eps k := le_add_of_nonneg_left (by positivity)
  have hr : R/(k:ℝ)^4 ≤ budget R eps k := le_add_of_nonneg_right he
  have ht : 0 ≤ toll p x := tsum_nonneg fun _ => (Risk.loss_bounds _).1
  have hp : cost p x ≤ u.base + eps := le_trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (u.same ▸ u.width : p.width ≤ D)) ht)) hex
  have lp := localize u.prefixChord bp hx hR he hA (by omega) decay
    (by linarith only [u.cheap,hp,hu]) (fun m _ hm => by
      have w := u.clip _ (pref_ideal (m:=m+2) ad.1 (by omega) (by omega) u.last)
      linarith only [w,hp,hu])
  obtain ⟨o,ho,h0,hov⟩ := u.approx
  have lo := localize u.fullChord bd ho hR he hA (by omega) decay
    (by linarith only [hov,hR,hr]) (fun m _ _ => by
      have w := u.floor _ (summable_join ho (sum_ideal d) (m+2)) (by simp [join,h0])
      linarith only [w,hov,hr])
  obtain ⟨f,hf,hdev,hf'⟩ := cap
  have la := transport hx ha u.minor hf hdev (3*k)
  have inv := invoice (m:=3*k+2) bp bd ho hx ha
    (fun j hj => u.cells j (by omega)) (fun j hj => u.hats j (by omega))
    u.same (fun j hj => same j (by omega)) u.width taps
    (u.moments x hx).1 (u.moments a ha).2
    (u.clip _ (pref_cut h0 ad (by omega))) hex
  have fin := final_cut (m:=3*k) bd (by omega) ho ha
  refine ⟨sub_nonneg.mpr (trial_lower u ha (by rw [same 0 (by omega),ad.1])),?_⟩
  have v : Z d o (3*k) + Z d a (3*k) ≤ (5*localization c A + 2*A)*budget R eps k :=
    by linarith only [la,hf',lp,lo]
  unfold upper
  linarith only [inv,fin,hov,hr,hu,mul_le_mul_of_nonneg_left v bd.big.le]

#print axioms start
#print axioms localize
#print axioms pref_cut
#print axioms pref_ideal
#print axioms trial_lower
#print axioms comparison
end
end Periodic.Quartic

