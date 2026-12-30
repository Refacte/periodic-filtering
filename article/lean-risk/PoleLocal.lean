import PoleBarrier
namespace Periodic.PoleLocal
noncomputable section
open PoleLoss
set_option maxHeartbeats 2500000
variable {a b t e r s x y z m p q : ℝ}

/-- The first cell has only the terminal positive arc. -/
theorem start {n : ℝ} (h : Arcs 0 e) (hm : 0 < m)
    (hl : e*(1-e)^2*m ≤ x) (hu : x ≤ 2*n) :
    right 0 e ≤ 10*(n/m) := by
  have hk : 0.4 ≤ (1-e)^2 := by nlinarith only [h.cap,sq_nonneg (0.312-e)]
  have hb : 0.4*(e*m) ≤ 2*n := by
    nlinarith only [hl, hu, mul_le_mul_of_nonneg_right hk (mul_nonneg h.term hm.le)]
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hm).mpr
  unfold right
  nlinarith only [hb,mul_nonneg (sq_nonneg e) hm.le]

theorem depth {n d : ℝ} (hm : 0 < m) (hn : 0 ≤ n)
    (hd : 0 < d → ∃ v : ℝ, 0 < v ∧ v ≤ 0.30 ∧
      d ≤ v^4/1.95^2 ∧ v*(1-v)^2*m ≤ 2*n) :
    d ≤ (6*(n/m))^4 := by
  rcases lt_or_ge 0 d with h|h
  · obtain ⟨v,hv,hu,hk,hx⟩ := hd h
    have hy : 0.4 ≤ (1-v)^2 := by nlinarith only [hu,sq_nonneg (0.30-v)]
    have hz : v ≤ 6*(n/m) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ hm).mpr
      nlinarith only [hx,hn,mul_le_mul_of_nonneg_right hy (mul_nonneg hv.le hm.le)]
    exact (hk.trans (div_le_self (by positivity) (by norm_num))).trans
      (pow_le_pow_left₀ hv.le hz _)
  · exact h.trans (by positivity)

/-- k,l are the arcs two cells earlier. The five d terms are depths at
the preceding two, current and following two knots. -/
theorem localBounds {k l d₀ d₁ d d₃ d₄ u v : ℝ}
    (hkl : Arcs k l) (hab : Arcs a b) (hte : Arcs t e) (hrs : Arcs r s)
    (h₀ : 0 ≤ d₀) (h₁ : 0 ≤ d₁) (hd : 0 ≤ d) (hs : d ≤ 0.0017)
    (h₃ : 0 ≤ d₃) (h₄ : d₄ ≤ 0.0017)
    (he₁ : right k l + left a b - 1 = 2*d₁-d₀-d)
    (he₂ : right a b + left t e - 1 = 2*d-d₁-d₃)
    (he₃ : right t e + left r s - 1 = 2*d₃-d-d₄)
    (hq : 0 < q) (hp : q ≤ p) (hu : u ≤ p/2) (hv : v ≤ p/2)
    (ht : 0 ≤ m+u+2*y-x-z)
    (hc : y < 0 → b = 0 ∧ (1-a ≤ 1/16 → m-(1-a)*p ≤ x))
    (he : 0 < z → e*y+(1-e)*z ≤ e*v)
    (hz : 0 < r → q*r*(1-s) ≤ 2*z) :
    (right t e+d)^4 ≤ 625*(right k l+d₀+d) ∧
    (q/(256*p))^4 ≤ right k l+d₀+d := by
  have hpos := hq.trans_le hp
  have hblock : Block a b t e (right k l + d₀ + d) d :=
    ⟨hab,hte,hd,hs,by linarith only [(intervals hkl).2.2.1,h₀],
      by linarith only [h₁,he₁],by linarith only [he₂,h₁,h₃]⟩
  apply PoleBarrier.shift (a:=a) (b:=b) (r:=r) (s:=s) (x:=x) (y:=y) (z:=z) (m:=m)
  refine ⟨hblock,hrs,by linarith only [he₃,h₃,h₄],hq,hp,
    by linarith only [hu,ht],?_,?_,hz⟩
  · intro hy
    obtain ⟨hb,hx⟩ := hc hy
    refine ⟨hb,fun ha => ?_⟩
    nlinarith only [hx ha,mul_le_mul_of_nonneg_right ha hpos.le,hpos]
  · intro h
    nlinarith only [he h,mul_le_mul_of_nonneg_left hv hte.term,
      mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-y)) hte.term]

#print axioms start
#print axioms depth
#print axioms localBounds
end
end Periodic.PoleLocal
