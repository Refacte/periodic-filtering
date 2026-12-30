import SpatialForce
import HalfLine

namespace Periodic.LagTwo
noncomputable section
open Grid Frame Horizon Spike Set Finset
set_option maxHeartbeats 2400000
variable {N : ℕ} {D d A : ℝ} {x z W : Path}

def strip (D d : ℝ) (i : ℕ) : ℝ := if i = 2 then d else D

def data (D d : ℝ) (i : ℕ) : ℝ := if i = 2 then D-d else 0

theorem forced (hn : 4 ≤ N) (h : ∀ i, W i ≤ 0.0000003)
    (g : Weighted.Pair (Physical.cells p) N W x z) :
    tap (Physical.cells p) N x 2 < -(P/4) := by
  apply SpatialForce.force hn Ppos (FiniteDual.continuous_cells cont N)
    (fun _ _ _ _ => Spike.pos _) _ _ _ g h
  · intro i hi _ t ht
    apply Spike.upper
    have e : 1 ≤ (i:ℝ) := by exact_mod_cast hi
    linarith [ht.1]
  · intro t ht
    apply Spike.lower
    push_cast
    linarith [ht.2]
  · intro u hu
    have e : Physical.cells p 0 = p := by ext; simp [Physical.cells]
    rw [e]
    exact Spike.start hu

theorem reprice (hn : 4 ≤ N) (hD : 0 ≤ D) (h : D < d)
    (hd : d ≤ 0.0000003) (g : Weighted.Pair (Physical.cells p) N (strip D d) x z) :
    z 2 = -d ∧ FiniteDual.optimum p N D + (d-D)*(P/4) ≤
      Weighted.price (Physical.cells p) N (strip D d) x := by
  have hw : ∀ i, strip D d i ≤ d := fun i => by unfold strip; split <;> linarith
  have ht := forced hn (fun i => (hw i).trans hd) g
  let b := tap (Physical.cells p) N x
  have hs : b 2 < -(P/4) := ht
  have hb : b 2 < 0 := by linarith only [hs,Ppos]
  have hd' := hD.trans h.le
  constructor
  · have a : b 2 * z 2 = Risk.loss (d*b 2) := g.active 2 (by omega)
    rw [Weighted.scale hd',Risk.loss,max_eq_left (neg_nonneg.mpr hb.le)] at a
    exact mul_left_cancel₀ hb.ne (by linarith only [a] : b 2*z 2 = b 2*(-d))
  · have e : Weighted.price (Physical.cells p) N (strip D d) x =
        J (Physical.cells p) N D x + (d-D)*Risk.loss (b 2) := by
      have he (i : ℕ) : Risk.loss (strip D d i * b i) =
          D*Risk.loss (b i) + (if i = 2 then (d-D)*Risk.loss (b 2) else 0) := by
        by_cases hi : i = 2
        · subst i
          rw [if_pos rfl,show strip D d 2 = d from rfl,Weighted.scale hd']
          ring
        · rw [if_neg hi,strip,if_neg hi,Weighted.scale hD,add_zero]
      unfold Weighted.price J
      change smooth _ _ _ + (∑ i ∈ range (N+1), Risk.loss (strip D d i * b i)) = _
      simp_rw [he]
      rw [sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq' _ 2,
        if_pos (Finset.mem_range.mpr (by omega)),add_assoc]
    rw [e]
    refine add_le_add (GapTransfer.upper HalfLine.density hD (by omega : 1 ≤ N) g.ends)
      (mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr h).le)
    exact le_trans (by linarith only [hs]) (le_max_left _ _)

theorem witness (hn : 4 ≤ N) (hA : 0 ≤ A) (h : 2*A < d) (hd : d ≤ 0.0000003) :
    ∃ f, Bowl.admissible d f ∧ Reversal.low f A = data (2*A) d ∧
      FiniteDual.optimum p N (2*A) + (d-2*A)*(P/4) - tail p N / 8 ≤ target p f := by
  have hN : 1 ≤ N := by omega
  have hw (i : ℕ) : 0 ≤ strip (2*A) d i ∧ strip (2*A) d i ≤ d := by
    unfold strip
    split <;> constructor <;> linarith
  have hc := FiniteDual.continuous_cells cont N
  have hp : ∀ i<N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < Physical.cells p i t := fun _ _ _ _ => Spike.pos _
  obtain ⟨u,hu,hm⟩ := Weighted.minimum hN (strip (2*A) d) hc
  obtain ⟨v,g⟩ := Weighted.pair hc hp (fun i => (hw i).1) hu hm
  have hy := Dual.lawful hc hp u
  obtain ⟨e,price⟩ := reprice hn (by positivity) h hd g
  obtain ⟨f,hf,hl,eq,hv⟩ := Glue.exists_signal hN (Spatial.joins hc hp g)
  have hh : FiniteDual.feasible N d f := by
    refine ⟨hf,hl,?_⟩
    intro j hj
    rw [hv j hj]
    exact ⟨(neg_le_neg (hw j).2).trans (g.box j hj).1,(g.box j hj).2⟩
  have he := (hv N le_rfl).trans (Spatial.endpoints g hy hN).2
  have hb := (hv (N-1) (by omega)).trans (Spatial.before g hy hN (fun i => (hw i).2.trans hd))
  obtain ⟨w,dw,lw,bw,ew,tw⟩ := Extend.extend hN hh he hb
  have adm : Bowl.admissible d w := ⟨dw,lw,bw⟩
  refine ⟨w,adm,?_,?_⟩
  · ext j
    unfold Reversal.low data
    by_cases hj : j ≤ N
    · rw [ew _ ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hj⟩,hv j hj]
      split
      · rename_i h2
        subst j
        rw [e,min_eq_left (by linarith : -d+2*A ≤ 0)]
        ring
      · rename_i h2
        have hh := (g.box j hj).1
        rw [strip,if_neg h2] at hh
        exact min_eq_right (by linarith)
    · rw [tw j (by omega),if_neg (by omega : j ≠ 2),min_eq_right (by linarith : 0 ≤ 0+2*A)]
  · refine le_trans (sub_le_sub ?_ le_rfl ) (Horizon.refund HalfLine.density adm tw)
    have ev := (GlobalSum.apply_cells cont hf.continuous N _ eq).trans (Spatial.equality hc hp g)
    apply le_trans price
    rw [← ev]
    apply le_of_eq
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (Nat.cast_nonneg _)]
    exact fun x hx => by dsimp; rw [ew x hx]

#print axioms forced
#print axioms reprice
#print axioms witness
end
end Periodic.LagTwo

