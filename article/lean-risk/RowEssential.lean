import RowNorm
namespace Periodic.RowEssential
open Set MeasureTheory RowWave RowNorm RowRoot
noncomputable section
set_option maxHeartbeats 2600000
variable {b K x : ℝ} {n : ℕ} {f : ℝ → ℝ}

def admissible (K : ℝ) (f : ℝ → ℝ) : Prop :=
  IntervalIntegrable f volume 0 1 ∧
    ∀ᵐ t ∂volume.restrict (uIoc (0:ℝ) 1), |f t| ≤ K

def trim (K : ℝ) (f : ℝ → ℝ) (t : ℝ) := if |f t| ≤ K then f t else 0

theorem trim_moments (hk : 0 ≤ K) (h : admissible K f) :
    bounded K (trim K f) ∧ first (trim K f) = first f ∧ right (trim K f) = right f := by
  have e : trim K f =ᵐ[volume.restrict (uIoc (0:ℝ) 1)] f :=
    h.2.mono (fun t ht => if_pos ht)
  have a := h.1.congr_ae e.symm
  refine ⟨⟨?_,a,a.continuousOn_mul continuous_id'.continuousOn⟩,?_,?_⟩
  · intro t _
    unfold trim
    split
    · assumption
    simpa using hk
  · apply intervalIntegral.integral_congr_ae_restrict
    exact e.mono (fun t ht => congrArg (fun z => (1-t)*z) ht)
  apply intervalIntegral.integral_congr_ae_restrict
  exact e.mono (fun t ht => congrArg (fun z => t*z) ht)

theorem pointwise (h : bounded K f) : admissible K f := by
  refine ⟨h.2.1,?_⟩
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => h.1 t ⟨ht.1.le,ht.2⟩

theorem incoming (hk : 0 < K) : (∃ f, admissible K f ∧ right f = x) ↔ |x| ≤ K*(1/2) := by
  constructor
  · rintro ⟨f,h,rfl⟩
    obtain ⟨p,_,v⟩ := trim_moments hk.le h
    obtain ⟨d,_,e⟩ := scale p (inv_pos.mpr hk).le
    rw [inv_mul_cancel₀ hk.ne'] at d
    have a := RowImage.into (f:=fun t => K⁻¹*trim K f t) d
    have w := RowLens.left (x:=right _) (y:=first _) (MomentLens.swap a)
    rw [e,v,abs_mul,abs_inv,abs_of_pos hk] at w
    exact (inv_mul_le_iff₀ hk).mp w
  intro h
  obtain ⟨f,p,q⟩ := initial hk h
  exact ⟨f,pointwise p,q⟩

/-- b=0 gives zero inflow. At b=1/2 the first cell is present with
no restriction on its left moment. -/
def solve (n : ℕ) (K b : ℝ) : Prop :=
  ∀ r : ℕ → ℝ, (∀ j ≤ n, |r j| ≤ 1) →
    ∃ (q : ℕ → ℝ) (g : ℕ → ℝ → ℝ),
      ((b=0 ∧ q 0=0) ∨ (b=1/2 ∧ ∃ f, admissible K f ∧ right f = q 0)) ∧
      ∀ j ≤ n, admissible K (g j) ∧ first (g j)+q j = r j ∧ right (g j) = q (j+1)

theorem reduce (hk : 0 < K) (hb : b=0 ∨ b=1/2) : solve n K b ↔ repair n K b := by
  constructor
  · intro h r hr
    obtain ⟨q,g,a,p⟩ := h r hr
    refine ⟨q,fun j => trim K (g j),?_,?_⟩
    · rcases a with ⟨rfl,t⟩|⟨rfl,t⟩
      · simp [t]
      exact (incoming hk).mp t
    intro j hj
    obtain ⟨k,u,v⟩ := p j hj
    obtain ⟨d,e,f⟩ := trim_moments hk.le k
    exact ⟨d,by rw [e,u],f.trans v⟩
  intro h r hr
  obtain ⟨q,g,a,p⟩ := h r hr
  refine ⟨q,g,?_,fun j hj => ⟨pointwise (p j hj).1,(p j hj).2⟩⟩
  rcases hb with rfl|rfl
  · exact Or.inl ⟨rfl,by simpa using a⟩
  exact Or.inr ⟨rfl,(incoming hk).mpr a⟩

theorem sharp (hk : 0 < K) (hb : b=0 ∨ b=1/2) (hx : 0 < x) (h : critical n b x) :
    solve n K b ↔ 1/x ≤ K := by
  rw [reduce hk hb,RowNorm.finite (by rcases hb with rfl|rfl <;> norm_num) hx h]

theorem uniform_free (hk : 0 < K) :
    (∀ n, solve n K 0) ↔ 1+Real.sqrt 2 ≤ K := by
  simp only [reduce hk (Or.inl rfl),free_cost]

theorem uniform_fixed (hk : 0 < K) :
    (∀ n, solve n K (1/2)) ↔ 2 ≤ K := by
  simp only [reduce hk (Or.inr rfl),fixed_cost]

#print axioms trim_moments
#print axioms pointwise
#print axioms incoming
#print axioms reduce
#print axioms sharp
#print axioms uniform_free
#print axioms uniform_fixed
end
end Periodic.RowEssential
