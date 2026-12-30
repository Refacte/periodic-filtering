import RecordLimit

namespace Periodic.GapTransfer
noncomputable section
open Horizon Grid Quartic
set_option maxHeartbeats 1300000
variable {p f : ℝ → ℝ} {N M : ℕ} {d D L U ε γ : ℝ} {x y : Path}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

/-- Independent finite records are allowed for the two widths. -/
theorem compare (hp : Density p) (hD : 0 ≤ D) (hd : D < d)
    (hN : 1 ≤ N) (hM : 1 ≤ M)
    (lo : L ≤ FiniteDual.optimum p N d) (hi : FiniteDual.optimum p M D ≤ U) :
    L - U - (tail p N + tail p M)/8 ≤ value p d - value p D := by
  have h := abs_le.mp (RecordLimit.error hp (hD.trans hd.le) hN)
  have g := abs_le.mp (RecordLimit.error hp hD hM)
  linarith [h.2,g.1]

theorem lower (hp : Density p) (hd : 0 ≤ d) (hN : 1 ≤ N)
    (hf : FiniteDual.feasible N d f) :
    (∫ t in (0:ℝ)..(N:ℝ), f t * p t) ≤ FiniteDual.optimum p N d := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := FiniteDual.strong hN hp.cont
    (fun t ht => hp.pos t ht.1) hd
  obtain ⟨_,_,g,_,_⟩ := v d (min_le_left _ _) le_rfl
  rw [FiniteDual.optimum,g.csSup_eq]
  exact g.2 ⟨f,hf,rfl⟩

theorem upper (hp : Density p) (hD : 0 ≤ D) (hM : 1 ≤ M) (hx : admits M x) :
    FiniteDual.optimum p M D ≤ Frame.J (Physical.cells p) M D x := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := FiniteDual.strong hM hp.cont
    (fun t ht => hp.pos t ht.1) hD
  obtain ⟨_,_,g,_,m⟩ := v D (min_le_left _ _) le_rfl
  rw [FiniteDual.optimum,g.csSup_eq]
  exact m x hx

/-- A single finite trial at each width suffices. The trials need not
be optimal. The terminal tap is charged in Frame.J. -/
theorem certificate (hp : Density p) (hD : 0 ≤ D) (hd : D < d) (hN : 1 ≤ N)
    (hf : FiniteDual.feasible N d f) (hx : admits N x)
    (hl : L ≤ ∫ t in (0:ℝ)..(N:ℝ), f t * p t)
    (hu : Frame.J (Physical.cells p) N D x ≤ U) :
    L - U - tail p N / 4 ≤ value p d - value p D := by
  have h := compare hp hD hd hN hN (hl.trans (lower hp (hD.trans hd.le) hN hf))
    ((upper hp hD hN hx).trans hu)
  linarith

theorem strict (hp : Density p) (hD : 0 ≤ D) (hd : D < d) (hN : 1 ≤ N)
    (hf : FiniteDual.feasible N d f) (hx : admits N x)
    (gap : Frame.J (Physical.cells p) N D x + tail p N / 4 <
      ∫ t in (0:ℝ)..(N:ℝ), f t * p t) :
    value p D < value p d := by
  have h := certificate hp hD hd hN hf hx le_rfl le_rfl
  linarith

theorem bank (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (hd : D < d) (hN : 1 ≤ N)
    (hf : FiniteDual.feasible N d f) (hx : admits N x)
    (hc : L ≤ ∫ t in (0:ℝ)..(N:ℝ), f t * Hat.profile s a l t)
    (hu : Frame.J (Physical.cells (Hat.profile s a l)) N D x ≤ U) :
    let p := Hat.profile s a l
    L - U - (∑ i ∈ s, (a i/l i)*Real.exp (-(l i*N)))/4 ≤
      value p d - value p D := by
  have h := certificate (Horizon.bank ha hl hn) hD hd hN hf hx hc hu
  rw [Horizon.tail,Balance.tail hl a N] at h
  exact h

def negative (p : ℝ → ℝ) (y : Path) := Risk.penalty (Moments.weights (Hat.hat p) y)

theorem affine (p : ℝ → ℝ) (y : Path) (D d : ℝ) :
    Objective.J p y d = Objective.J p y D + (d-D)*negative p y := by
  unfold Objective.J negative
  ring

theorem floor (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ d) (hy : Infimum.full y) :
    value (Hat.profile s a l) d ≤ Objective.J (Hat.profile s a l) y d := by
  rw [RecordLimit.identify ha hl hn hd]
  unfold Objective.optimum
  refine csInf_le ?_ ⟨y,hy,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [← KernelLimit.price (KernelLimit.bank ha hl hn) d hz.1]
  exact tsum_nonneg (KernelLimit.positive hd _ _)

/-- At smaller width every near-minimizing height array needs this
much total negative tap mass. This holds also at D = 0. -/
theorem penalty (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (hd : D < d) (hy : Infimum.full y)
    (he : Objective.J (Hat.profile s a l) y D ≤ value (Hat.profile s a l) D + ε) :
    let p := Hat.profile s a l
    (value p d - value p D - ε)/(d-D) ≤ negative p y := by
  have h := floor ha hl hn (hD.trans hd.le) hy
  rw [affine _ _ D d] at h
  apply (div_le_iff₀ (sub_pos.mpr hd)).mpr
  linarith

theorem witness {b : Path} (h : 0 < Risk.penalty b) : ∃ j, b j < 0 := by
  by_contra! hn
  have he : ∀ i, Risk.loss (b i) = 0 := fun i => max_eq_right (neg_nonpos.mpr (hn i))
  simp [Risk.penalty,he] at h

theorem forced (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (hd : D < d) (hy : Infimum.full y)
    (he : Objective.J (Hat.profile s a l) y D ≤ value (Hat.profile s a l) D + ε)
    (hg : ε < value (Hat.profile s a l) d - value (Hat.profile s a l) D) :
    ∃ j, Moments.weights (Hat.hat (Hat.profile s a l)) y j < 0 := by
  exact witness ((div_pos (sub_pos.mpr hg) (sub_pos.mpr hd)).trans_le
    (penalty ha hl hn hD hd hy he))

/-- Directly checkable certificate, including a user-selected excess budget. -/
theorem quantitative (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (hd : D < d) (hN : 1 ≤ N)
    (hf : FiniteDual.feasible N d f) (hx : admits N x)
    (hc : L ≤ ∫ t in (0:ℝ)..(N:ℝ), f t * Hat.profile s a l t)
    (hu : Frame.J (Physical.cells (Hat.profile s a l)) N D x ≤ U)
    (hg : γ ≤ L - U - (∑ i ∈ s, (a i/l i)*Real.exp (-(l i*N)))/4)
    (hy : Infimum.full y)
    (he : Objective.J (Hat.profile s a l) y D ≤
      Objective.optimum (Hat.profile s a l) Infimum.full D + ε)
    (hs : ε < γ) :
    let p := Hat.profile s a l
    (γ-ε)/(d-D) ≤ negative p y ∧ ∃ j, Moments.weights (Hat.hat p) y j < 0 := by
  have gap := hg.trans (bank ha hl hn hD hd hN hf hx hc hu)
  rw [← RecordLimit.identify ha hl hn hD] at he
  exact ⟨(div_le_div_of_nonneg_right (sub_le_sub_right gap ε)
    (sub_pos.mpr hd).le).trans (penalty ha hl hn hD hd hy he),
    forced ha hl hn hD hd hy he (hs.trans_le gap)⟩

/-- At the other end of a width interval, the secant supplies an upper bound. -/
theorem reverse (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (hd : D < d) (hy : Infimum.full y)
    (he : Objective.J (Hat.profile s a l) y d ≤ value (Hat.profile s a l) d + ε) :
    let p := Hat.profile s a l
    negative p y ≤ (value p d - value p D + ε)/(d-D) := by
  have h := floor ha hl hn hD hy
  rw [affine _ _ D d] at he
  apply (le_div_iff₀ (sub_pos.mpr hd)).mpr
  linarith

theorem flat (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (hd : D < d) (hy : Infimum.full y)
    (he : Objective.J (Hat.profile s a l) y d = value (Hat.profile s a l) d)
    (hg : value (Hat.profile s a l) d = value (Hat.profile s a l) D) :
    ∀ j, 0 ≤ Moments.weights (Hat.hat (Hat.profile s a l)) y j := by
  have h := reverse ha hl hn hD hd hy (ε:=0) (by rw [he,add_zero])
  dsimp only at h
  rw [hg,sub_self,add_zero,zero_div] at h
  have hs := Link.taps hy.1 (Hat.total_mass s a l hl).summable
  intro j
  have he' := (Risk.summable_loss hs).le_tsum j (fun i _ => (Risk.loss_bounds _).1)
  exact neg_nonpos.mp ((le_max_left _ _).trans (he'.trans h))

#print axioms compare
#print axioms lower
#print axioms upper
#print axioms certificate
#print axioms strict
#print axioms bank
#print axioms affine
#print axioms floor
#print axioms penalty
#print axioms witness
#print axioms forced
#print axioms quantitative
#print axioms reverse
#print axioms flat
end
end Periodic.GapTransfer

