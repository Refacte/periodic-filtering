import TaperArcs
import TaperLoss

namespace Periodic.TaperStart
noncomputable section
open Grid Frame Contacts Set TaperArcs TaperLoss
set_option maxHeartbeats 2100000
variable {P : Physical.Cells} {D : ℝ} {N i s : ℕ} {x z c : Path}

/-- A numerical version of the beginning of the monotone argument at the
smaller depth 3/2000. We use only b > 1/4 to exclude a negative next height. -/
theorem central (g : Stationary P N D x z) (h : Lawful P N x)
    (v : MonoGrid.Bounds P N x c) (hN : 1 ≤ N) (hi : i ≤ N) (hd : z i ≤ -0.0015) :
    i+1 < N ∧ 0 < x (i+1) ∧ 0 ≤ x (i+1+1) ∧
      c (i+1)*0.29182/2 ≤ x (i+1) ∧ A P x (i+1) ≤ (1-0.28095)^2-0.0015-1/2 := by
  have hz : z i < 0 := by linarith
  obtain ⟨m,n,yl,yr,pl,pr⟩ := Isolate.isolate g h hN hi hz
  have hx := depressed g h hN hi hz
  have hl := h (i-1) (by omega)
  have hh : i-1+1 = i := by omega
  rw [hh] at hl
  obtain ⟨a,ha,e₁,e₂⟩ := hl.lr pl hx
  obtain ⟨b,hb,e₃,e₄⟩ := (h i (by omega)).rl hx pr
  have al : A P x (i-1) = 1/2 - (1-a)^2 := by unfold A; rw [hh];exact e₁
  have bl : B P x (i-1) = -1/2 + a^2 := by unfold B;rw [hh];exact e₂
  have ar : A P x i = -1/2 + b^2 := e₃
  have br : B P x (i+1-1) = 1/2 - (1-b)^2 := by rw [Nat.add_sub_cancel];exact e₄
  have q₁ : -1/2 < B P x (i-1-1) := (h _ (by omega)).posR (by rwa [show i-1-1+1=i-1 by omega])
  have eq₁ := g.balance (i-1) (by omega) (by omega)
  rw [hh] at eq₁
  have eq : 2 * (-z i) = a^2+b^2-1 := by
    linarith only [g.balance i (by omega) (by omega),bl,ar,yl,yr]
  have hu : -z i < (1-a)^2 := by
    linarith only [eq₁,q₁,al,yl,(g.box (i-1-1) (by omega)).2]
  have low := v.central i (by omega) (by omega) pl hx pr (nonpositive g hi hz) a ha b hb bl ar
  have pos := v.pos (i+1) (by omega) (by omega)
  have wa : a ≤ 1-0.03872 := by
    by_contra! e
    linarith only [hu,hd,pow_le_pow_left₀ (sub_nonneg.mpr ha.2.le)
      (show 1-a ≤ 0.03872 by linarith) 2]
  have wb : 0.28095 < b := by
    by_contra! e
    linarith only [eq,hd,pow_le_pow_left₀ ha.1.le wa 2,pow_le_pow_left₀ hb.1.le e 2]
  have nn := MonoGrid.next_nonneg g h v (by omega) (by omega) pr hb (by linarith) br
  refine ⟨by omega,pr,nn,?_,?_⟩
  · have hu' : 0.29182 ≤ b*(2-a) := by
      linarith only [mul_le_mul wb.le (show 1+0.03872 ≤ 2-a by linarith)
        (by norm_num) hb.1.le]
    linarith only [low,mul_le_mul_of_nonneg_left hu' pos.le]
  · have e := g.balance (i+1) (by omega) (by omega)
    rw [br,Nat.add_sub_cancel] at e
    linarith only [e,yr,hd,(g.box (i+1+1) (by omega)).2,
      pow_le_pow_left₀ (sub_nonneg.mpr hb.2.le) (sub_le_sub_left wb.le 1) 2]

theorem small_arc {p : ℝ → ℝ} {u v : ℝ} (hp : Continuous p)
    (hpos : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (hx : 0 < u) (hy : 0 ≤ v) (ha : Frame.left p u v ≤ (1-0.28095)^2-0.0015-1/2) :
    ∃ t r : ℝ, 0 < t ∧ t < 0.304 ∧ t < r ∧ r ≤ 1 ∧
      Physical.kernel p u v t = 0 ∧ Physical.kernel p u v r = 0 ∧
      Frame.right p u v = 1/2+t^2-r^2 := by
  obtain ⟨t,r,ht,htr,hr,et,er⟩ := roots hp hx hy (by linarith : Frame.left p u v < 1/2)
  obtain ⟨a,b⟩ := arcs hp hpos ht hr htr et er
  refine ⟨t,r,ht,?_,htr,hr,et,er,b⟩
  by_contra! he
  linarith only [ha,a,sq_nonneg (1-r),pow_le_pow_left₀ (sub_nonneg.mpr (htr.le.trans hr))
    (sub_le_sub_left he 1) 2]

theorem second (g : Stationary P N D x z) (h : Lawful P N x)
    (hs : s+1 < N) (hp : Continuous (P s)) {q t r : ℝ} (hq : 0 < q)
    (hu : ∀ u ∈ Ioo (0:ℝ) 1, 0.69*q ≤ P s u)
    (hx : 0 < x s) (hy : 0 ≤ x (s+1)) (hy' : x (s+1)/q ≤ 0.015)
    (hz : -0.0017 < z (s+1+1))
    (ht : 0 < t) (ht' : t < 0.304) (htr : t < r) (hr : r ≤ 1)
    (et : Physical.kernel (P s) (x s) (x (s+1)) t = 0)
    (er : Physical.kernel (P s) (x s) (x (s+1)) r = 0)
    (hb : B P x s = 1/2+t^2-r^2) :
    0.275 < A P x (s+1) := by
  have h₁ := final_height hp hu ht hr htr et er
  have h₂ : 1-r < 0.0631 := by
    by_contra! hv
    have w := mul_le_mul (show 0.69 ≤ 1-t by linarith) hv (by norm_num) (by linarith)
    linarith only [h₁,(div_le_iff₀ hq).mp hy',mul_le_mul_of_nonneg_left w hq.le,hq]
  have e := g.balance (s+1) (by omega) hs
  rw [Nat.add_sub_cancel,top g h (by omega) (by omega) hx.le,top g h (by omega) hs.le hy] at e
  linarith only [e,hb,hz,h₂,pow_le_pow_left₀ ht.le ht'.le 2,sq_nonneg (1-r)]

#print axioms central
#print axioms small_arc
#print axioms second
end
end Periodic.TaperStart
