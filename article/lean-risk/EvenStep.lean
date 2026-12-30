import EvenCross
import EvenJensen
namespace Periodic.EvenStep
noncomputable section
open Real Finset
set_option maxHeartbeats 2600000

/-- Data on cells i-1,i with i=j+2.  Write u=q_j, q=q_i, X=X_j,
Y=X_i.  All height and density data are divided by the same m_i.
The data include the unintegrated contact inequalities and the
first-moment bounds supplied by the kernel argument. -/
structure Row (u q X Y : ℝ) where
  a : ℝ
  b : ℝ
  t : ℝ
  e : ℝ
  d : ℝ
  pre : ℝ
  post : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  P : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hb' : b ≤ 0.312
  ht : 0 ≤ t
  ht' : t ≤ 1
  he : 0 ≤ e
  he' : e ≤ 0.312
  hd : d ≤ (6*q)^4
  hp : 0 ≤ pre
  hf : 0 ≤ post
  contact : 0 < x → d=0
  left : x ≤ 0 → t=0
  prev : a^2=X+b^2+d-2*pre
  bal : (1-t)^2=(1-a)^2+2*b-b^2+e^2+pre+post-2*d
  next : Y=t^2+2*e-e^2+d
  cap : y ≤ 2*q
  terminal : 0 < e → 0 < y ∧ e*((1-e)^2-x) ≤ (1-e)*y
  positive : 0 ≤ P
  mass : (1-(1+log (1/u))*u)*P ≤ log (1/u)^2
  quad : 0 < x → a < 1 → x ≤ exp (log (1/u)*a)*P*a*b/2
  green : 0 < x → (1-t)*(1-x)=t*y+z
  secant : 0 < x → (1-t)^2*exp (-(log (1/u)*t)) ≤ z
  shift : 0 < x → ∃ (n : ℕ) (w r : Fin n → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i)=1 ∧ (∑ i, w i*exp (-r i))=q ∧
      z ≤ ∑ i, w i*exp (-(r i*t))

variable {u q X Y : ℝ}

lemma cutoff (hq : 0 < q) (h : q ≤ 1/2400) : 7.78 ≤ log (1/q) := by
  apply exp_le_exp.mp
  rw [exp_log (by positivity)]
  refine le_trans (exp_le_exp.mpr (by norm_num : (7.78:ℝ)≤7.783)) (EvenScalar.anchor.2.le.trans ?_)
  rw [le_div_iff₀ hq]
  linarith

theorem small (r : Row u q X Y) (hu : 0 < u) (h : u ≤ q)
    (hq : q ≤ 1/2400) (hx : X ≤ 16*u) : Y ≤ 16*q := by
  let s := 4*√u
  let L := log (1/u)
  have hs : 0 < s := by unfold s; positivity
  have su : s^2=16*u := by unfold s; rw [mul_pow,sq_sqrt hu.le]; ring
  have rel : s^2*exp L=16 := by
    unfold L
    rw [su,exp_log (by positivity)]
    field_simp
  obtain ⟨hL,h₀,h₁,h₂⟩ := EvenScalar.scale hs (by linarith) rel
  have lu : 0 ≤ L := by linarith
  have pq := hu.trans_le h
  have ht : r.t ≤ 0.625*s := by
    rcases le_or_gt r.x 0 with hn|hp
    · rw [r.left hn]
      positivity
    have d := r.contact hp
    obtain ⟨ga,gb,gc,gd⟩ := EvenShape.arc (a:=r.a) (e:=r.e) r.hb r.hb' r.ht r.ht' r.hp r.hf hs h₀.le
      (show X ≤ s^2 by linarith) (by linarith only [r.prev,d]) (by linarith only [r.bal,d])
    apply EvenBound.shorten hs r.hb gb gc
    intro hb
    obtain ⟨_,w,rr,hw,hw',hrr,hz⟩ := r.shift hp
    have htmp := EvenJensen.shift (r:=rr) hw hw' hrr pq r.ht r.ht'
    refine ⟨r.x,EvenCross.lower r.ht (gd.trans h₀.le) (cutoff pq hq) (by linarith [r.cap])
      (r.green hp) (hz.trans htmp),?_⟩
    exact EvenCross.upper hs r.ha r.hb gb hb r.positive
      (EvenCross.moment hs h₀.le h₁.le su r.positive r.mass) h₂.le lu h₁.le (r.quad hp ga)
  rw [r.next]
  refine EvenBound.localBound su h pq hq r.ht ht r.he r.he'
    (EvenCross.terminal r.he pq r.cap r.terminal ?_) r.hd
  intro hy hp
  exact EvenCross.lift r.ht ht h₀.le lu h₁.le hy.le (r.green hp) (r.secant hp)

#print axioms cutoff
#print axioms small
end
end Periodic.EvenStep
