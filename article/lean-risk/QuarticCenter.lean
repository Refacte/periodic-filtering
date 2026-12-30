import QuarticLoss
namespace Periodic.QuarticCenter
open QuarticRows QuarticMass QuarticLoss QuarticSites Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {v r E : ℝ} {s t : ℕ}

theorem count (hv : 0 ≤ v) (k n : ℕ) :
    ∑ i ∈ range n, charge v k i ≤ k*v := by
  by_cases h : n ≤ k
  · have h' : ∑ i ∈ range n, charge v k i = n*v := by
      rw [sum_congr rfl (g := fun _ => v) (fun i hi => by
        rw [charge,if_pos ((mem_range.mp hi).trans_le h)])]
      simp
    rw [h']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hv
  · have h' : ∑ i ∈ range n, charge v k i = ∑ i ∈ range k, charge v k i := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      rw [charge,if_neg (by simpa only [mem_range] using hi)]
    rw [h',sum_congr rfl (g := fun _ => v) (fun i hi => by
      rw [charge,if_pos (mem_range.mp hi)])]
    simp

theorem total (hr : 0 < r) (hu : r ≤ 23/10) (hv : 0 ≤ v)
    (hk : ((s:ℝ)+t)*v ≤ 2) (n : ℕ) :
    (∑ i ∈ range n, (bound v (leftHeight i) s i + bound v (rightHeight r i) t i)) ≤
      (A+2*B+M*budget)*v^4 := by
  have he (i : ℕ) :
      bound v (leftHeight i) s i + bound v (rightHeight r i) t i =
      (A*((leftHeight i)^2+(rightHeight r i)^2) +
       B*(charge v s i+charge v t i) + M*(weight (leftHeight i)+weight (rightHeight r i)))*v^4 := by
    unfold bound
    ring
  simp_rw [he]
  rw [← sum_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hc : (∑ i ∈ range n, (charge v s i + charge v t i)) ≤ 2 := by
    rw [sum_add_distrib]
    linarith only [count hv s n,count hv t n,hk]
  have h1 := mul_le_mul_of_nonneg_left (square hr hu n).le nonneg.1
  have h2 := mul_le_mul_of_nonneg_left hc nonneg.2.1
  have h3 := mul_le_mul_of_nonneg_left (weighted hr hu n) nonneg.2.2
  linarith only [h1,h2,h3]

theorem finite_sum {a b : ℕ → ℝ} (hr : 0 < r) (hu : r ≤ 23/10) (hv : 0 ≤ v)
    (hk : ((s:ℝ)+t)*v ≤ 2) (ha : ∀ i, |a i| ≤ bound v (leftHeight i) s i)
    (hb : ∀ i, |b i| ≤ bound v (rightHeight r i) t i) (n : ℕ) :
    |∑ i ∈ range n, (a i+b i)| ≤ (A+2*B+M*budget)*v^4 := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (total hr hu hv hk n)
  exact sum_le_sum fun i _ => (abs_add_le _ _).trans (add_le_add (ha i) (hb i))

theorem central {a b : ℕ → ℝ} (hr : 0 < r) (hu : r ≤ 23/10) (hv : 0 < v)
    (hk : ((s:ℝ)+t)*v ≤ 2) (ha : ∀ i, |a i| ≤ bound v (leftHeight i) s i)
    (hb : ∀ i, |b i| ≤ bound v (rightHeight r i) t i)
    (he : Tendsto (fun n => ∑ i ∈ range n, (a i+b i)) atTop (𝓝 E)) :
    |E| < 0.00014*v^4 := by
  have hh := le_of_tendsto he.abs (Eventually.of_forall (finite_sum hr hu hv.le hk ha hb))
  exact hh.trans_lt (mul_lt_mul_of_pos_right aggregate (by positivity))

theorem combine {Y S : ℝ} (hv : 0 < v) (hc : |E| < 0.00014*v^4)
    (hS : 0.04534 < S ∧ S < 0.04957) (he : Y = S*v^4+E) :
    0.04520 < Y/v^4 ∧ Y/v^4 < 0.04971 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp hc
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨by linarith only [hl,he,mul_lt_mul_of_pos_right hS.1 (pow_pos hv 4)],
    by linarith only [hu,he,mul_lt_mul_of_pos_right hS.2 (pow_pos hv 4)]⟩

#print axioms count
#print axioms total
#print axioms finite_sum
#print axioms central
#print axioms combine
end
end Periodic.QuarticCenter

