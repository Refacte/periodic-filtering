import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Finset
namespace Filter128.Price

def tailEq (d d₀ : ℕ → ℝ) : Prop := ∃ N, ∀ i ≥ N, d i = d₀ i
def power (g j d : ℕ → ℝ) (k : ℕ) : ℝ := (g k * d k - j k)^2
def charge (g j C : ℕ → ℝ) (k : ℕ) : ℝ := (g k * C k + j k)^2
def bad (g j C d₀ : ℕ → ℝ) : Set ℝ :=
  {x | ∃ d, tailEq d d₀ ∧ (∃ k, d k + C k ≤ 0) ∧ x = ∑' i, power g j d i}

variable {g j C d d₀ : ℕ → ℝ}

theorem stable (he : tailEq d d₀) (hs : Summable (power g j d₀)) :
    Summable (power g j d) := by
  obtain ⟨N,h⟩ := he
  apply (summable_nat_add_iff N).mp
  refine ((summable_nat_add_iff N).mpr hs).congr ?_
  intro i
  simp only [power, h (i+N) (Nat.le_add_left _ _)]

theorem debit (k : ℕ) (hg : 0 < g k) (hp : 0 ≤ g k*C k+j k)
    (h : d k + C k ≤ 0) : charge g j C k ≤ power g j d k := by
  have hi : g k*C k+j k ≤ -(g k*d k-j k) := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hg.le h]
  unfold charge power
  nlinarith [mul_self_le_mul_self hp hi]

theorem lower_iff (hg : ∀ k, 0 < g k) (hp : ∀ k, 0 ≤ g k*C k+j k)
    (hs : Summable (power g j d₀)) (B : ℝ) :
    B ∈ lowerBounds (bad g j C d₀) ↔ ∀ k, B ≤ charge g j C k := by
  constructor
  · intro hb k
    by_contra! h
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_sum_nat_add (power g j d₀)).eventually
        (gt_mem_nhds (sub_pos.mpr h)))
    let n := N+k+1
    have hk : k < n := by unfold n; omega
    have hn : N ≤ n := by unfold n; omega
    let y (i : ℕ) : ℝ := if i < n then (if i = k then -C i else j i / g i) else d₀ i
    have he : tailEq y d₀ := by
      refine ⟨n,fun i hi => ?_⟩
      simp [y,not_lt.mpr hi]
    have hy : y k+C k ≤ 0 := by simp [y,hk]
    have hl : B ≤ ∑' i, power g j y i := hb ⟨y,he,⟨k,hy⟩,rfl⟩
    have ht : (fun i => power g j y (i+n)) = fun i => power g j d₀ (i+n) := by
      funext i
      simp [power,y,not_lt.mpr (Nat.le_add_left n i)]
    have hd : (∑ i ∈ range n, power g j y i) = charge g j C k := by
      calc
        _ = ∑ i ∈ range n, if i = k then charge g j C i else 0 := by
          apply sum_congr rfl
          intro i hi
          have hlt := mem_range.mp hi
          by_cases hki : i = k
          · subst i
            simp only [power,y,if_pos hk,if_true,charge]
            ring
          · simp [power,y,hlt,hki,mul_div_cancel₀ _ (hg i).ne']
        _ = _ := by rw [sum_ite_eq',if_pos (mem_range.mpr hk)]
    rw [← (stable he hs).sum_add_tsum_nat_add n,hd,ht] at hl
    have htail : (∑' i, power g j d₀ (i+n)) < B - charge g j C k := hN n hn
    linarith
  · rintro h x ⟨y,he,⟨k,hk⟩,rfl⟩
    exact (h k).trans ((debit k (hg k) (hp k) hk).trans
      ((stable he hs).le_tsum k (fun i _ => sq_nonneg _)))

theorem sharp (hg : ∀ k, 0 < g k) (hp : ∀ k, 0 ≤ g k*C k+j k)
    (hs : Summable (power g j d₀)) (k : ℕ) (hm : ∀ i, charge g j C k ≤ charge g j C i) :
    IsGLB (bad g j C d₀) (charge g j C k) :=
  ⟨(lower_iff hg hp hs _).mpr hm, fun _ hx => (lower_iff hg hp hs _).mp hx k⟩

theorem strict (hg : ∀ k, 0 < g k) (hp : ∀ k, 0 ≤ g k*C k+j k)
    (hs : Summable (power g j d₀)) (live : ∀ N, ∃ i ≥ N, 0 < power g j d₀ i)
    (he : tailEq d d₀) (k : ℕ) (hk : d k + C k ≤ 0) :
    charge g j C k < ∑' i, power g j d i := by
  have ht := stable he hs
  obtain ⟨N,hN⟩ := he
  obtain ⟨i,hi,hp'⟩ := live (N+k+1)
  have hp'' : 0 < power g j d i := by
    unfold power at hp' ⊢
    rw [hN i (by omega)]
    exact hp'
  have hn : k ∉ ({i} : Finset ℕ) := by simp; omega
  have hz := ht.sum_le_tsum ({k,i} : Finset ℕ) (fun j _ => sq_nonneg _)
  rw [sum_insert hn,sum_singleton] at hz
  exact lt_of_le_of_lt (debit k (hg k) (hp k) hk)
    (lt_of_lt_of_le (lt_add_of_pos_right _ hp'') hz)

#print axioms stable
#print axioms debit
#print axioms lower_iff
#print axioms sharp
#print axioms strict
end Filter128.Price
