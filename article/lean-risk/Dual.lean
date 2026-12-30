import Weak
import Primal
import KKT
import Isolate
import Shape

namespace Periodic.Dual
noncomputable section
open Grid Frame Finset MeasureTheory
set_option maxHeartbeats 1700000
variable {P : Physical.Cells} {N : ℕ} {D : ℝ} {x z : Path}

def witness (P : Physical.Cells) (x z : Path) : Physical.Cells :=
  fun i => Primal.signal (P i) (x i) (x (i+1)) (z i) (z (i+1))

def slope (P : Physical.Cells) (x z : Path) (i : ℕ) :=
  if i = 0 then z 1 - z 0 - A P x 0 else z i - z (i-1) + B P x (i-1)

theorem lawful (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (x : Path) :
    Contacts.Lawful P N x := fun i hi => Shape.laws (hp i hi) (hq i hi) _ _

theorem joins (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (g : Stationary P N D x z) :
    Weak.joins N (witness P x z) z (slope P x z) := by
  intro i hi
  obtain ⟨hd,hl,h0,h1,d0,d1,_⟩ := Primal.piece (hp i hi) (hq i hi)
    (x i) (x (i+1)) (z i) (z (i+1))
  refine ⟨hd,hl,h0,h1,d0.trans ?_,d1.trans ?_⟩
  · by_cases he : i = 0
    · subst i; rfl
    rw [slope,if_neg he]
    change z (i+1)-z i-A P x i = _
    linarith only [g.balance i (by omega) hi]
  · rw [slope,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    rfl

theorem equality (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (g : Stationary P N D x z) :
    Weak.value P (witness P x z) N = J P N D x := by
  rw [Weak.identity hp (joins hp hq g) g.ends,J,smooth,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    obtain ⟨_,_,_,_,_,_,he⟩ := Primal.piece (hp i h) (hq i h)
      (x i) (x (i+1)) (z i) (z (i+1))
    unfold Physical.cost Physical.error witness
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [he] with t ht
    rw [ht,sg]
    split
    · rename_i ht'
      rw [neg_one_mul,abs_of_neg ht']
    · rename_i ht'
      rw [one_mul,abs_of_nonneg (le_of_not_gt ht')]
  · exact sum_congr rfl fun i hi => g.active i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem minimal {N : ℕ} (_hn : 1 ≤ N) {P : Physical.Cells} (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    {D : ℝ} {x z : Path} (g : Stationary P N D x z) :
    ∀ y, Quartic.admits N y → J P N D x ≤ J P N D y := by
  intro y hy
  rw [← equality hp hq g]
  exact Weak.weak hp (joins hp hq g) g.box hy

theorem positive_taps (hN : 1 ≤ N) (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    (hD : 1/16 ≤ D) (hx : Quartic.admits N x)
    (hm : ∀ y, Quartic.admits N y → J P N D x ≤ J P N D y) :
    ∀ i ≤ N, 0 ≤ tap P N x i := by
  obtain ⟨z,g⟩ := KKT.pair (by linarith) hp hq hx hm
  intro i hi
  by_contra! ht
  have he := g.active i hi
  rw [Risk.loss,max_eq_left (neg_nonneg.mpr ht.le)] at he
  have hf := Isolate.strict g (lawful hp hq x) hN hi
  have hv := mul_neg_of_neg_of_pos ht (show 0 < z i + D by linarith)
  nlinarith

/-- Common optimizer and value over the entire interval of widths. -/
theorem common (hn : 1 ≤ N) (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (hD : 0 ≤ D) :
    ∃ x z, Quartic.admits N x ∧
      (∀ i ≤ N, -(1/16:ℝ) < z i ∧ z i ≤ 0) ∧
      ∀ d, min D (1/16) ≤ d → d ≤ D →
        Stationary P N d x z ∧ J P N d x = J P N D x ∧
        ∀ y, Quartic.admits N y → J P N d x ≤ J P N d y := by
  obtain ⟨x,z,g⟩ := KKT.exists_pair hn hD hp hq
  have h := lawful hp hq x
  refine ⟨x,z,g.ends,fun i hi => ⟨Isolate.strict g h hn hi,(g.box i hi).2⟩,?_⟩
  intro d hd hu
  have gd := Isolate.retarget g h hn hd hu
  exact ⟨gd,(equality hp hq gd).symm.trans (equality hp hq g),minimal hn hp hq gd⟩

#print axioms lawful
#print axioms joins
#print axioms equality
#print axioms minimal
#print axioms positive_taps
#print axioms common
end
end Periodic.Dual
