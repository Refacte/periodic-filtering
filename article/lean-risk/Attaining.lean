import FiniteDual
import Extend

namespace Periodic.Attaining
noncomputable section
open Grid Frame Glue MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1650000

variable {P F : Physical.Cells} {x z v : Path} {p : ℝ → ℝ}

def velocity (P : Physical.Cells) (x : Path) (b : ℝ) : ℕ → ℝ
  | 0 => b
  | n+1 => velocity P x b n + A P x n + B P x n

def position (P : Physical.Cells) (x : Path) (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | n+1 => position P x a b n + velocity P x b n + A P x n

def matched (F : Physical.Cells) (z v : Path) :=
  ∀ i, Differentiable ℝ (F i) ∧ LipschitzWith 1 (deriv (F i)) ∧
    F i 0 = z i ∧ F i 1 = z (i+1) ∧ deriv (F i) 0 = v i ∧ deriv (F i) 1 = v (i+1)

/-- The free initial position and velocity need no stationarity or boundary
conditions. The two signed moments supply all subsequent position and slope data. -/
theorem produce (hc : ∀ i, Continuous (P i))
    (hp : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (x : Path) (a b : ℝ) :
    matched (Dual.witness P x (position P x a b)) (position P x a b) (velocity P x b) := by
  intro i
  obtain ⟨hd,hl,h₀,h₁,d₀,d₁,_⟩ := Primal.piece (hc i) (hp i) (x i) (x (i+1))
    (position P x a b i) (position P x a b (i+1))
  refine ⟨hd,hl,h₀,h₁,d₀.trans ?_,d₁.trans ?_⟩
  · rw [position,A]
    ring
  · rw [position,velocity,A,B]
    ring

def stage (F : Physical.Cells) : ℕ → ℝ → ℝ
  | 0 => F 0
  | n+1 => splice n (stage F n) (fun t => F n (t-n))

theorem stages (h : matched F z v) (n : ℕ) :
    Differentiable ℝ (stage F n) ∧ LipschitzWith 1 (deriv (stage F n)) ∧
      stage F n n = z n ∧ deriv (stage F n) n = v n := by
  induction n with
  | zero =>
    obtain ⟨hd,hl,ha,_,hu,_⟩ := h 0
    rw [stage,Nat.cast_zero]
    exact ⟨hd,hl,ha,hu⟩
  | succ n ih =>
    obtain ⟨hf,hfl,h0,h1⟩ := ih
    obtain ⟨hd,hl,ha,hb,hu,hv⟩ := h n
    let g (t : ℝ) := F n (t-n)
    obtain ⟨hg,hgl,he⟩ := shift hd hl n
    have e : stage F n n = g n := by simp [g,h0,ha]
    have de : deriv (stage F n) n = deriv g n := by unfold g; rw [he,h1,sub_self,hu]
    have j := match_deriv hf hg e de
    have jd : deriv (stage F (n+1)) = splice n (deriv (stage F n)) (deriv g) :=
      funext fun t => (j t).deriv
    refine ⟨fun t => (j t).differentiableAt,?_,?_,?_⟩
    · rw [jd];exact join_lip hfl hgl de
    · rw [stage,Nat.cast_succ,last e _ (by linarith)]
      simpa [g] using hb
    · rw [Nat.cast_succ,jd,last de _ (by linarith)]
      unfold g
      rw [he]
      simpa using hv

theorem persists {n m : ℕ} (h : n ≤ m) {t : ℝ} (ht : t ≤ n) :
    stage F m t = stage F n t := by
  induction m,h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [stage,first _ (ht.trans (by exact_mod_cast hm)),ih]

def assembled (F : Physical.Cells) (t : ℝ) := stage F (Extend.index t) t

theorem agrees (F : Physical.Cells) (n : ℕ) {t : ℝ} (ht : t ≤ n) :
    assembled F t = stage F n t := by
  rcases le_total n (Extend.index t) with h|h
  · exact persists h ht
  · have e : t < (Extend.index t:ℝ) := Classical.choose_spec (exists_nat_gt t)
    exact (persists h e.le).symm

theorem join (h : matched F z v) :
    Differentiable ℝ (assembled F) ∧ LipschitzWith 1 (deriv (assembled F)) ∧
      assembled F 0 = z 0 ∧ deriv (assembled F) 0 = v 0 ∧
      ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, Physical.cells (assembled F) i t = F i t := by
  have hd (n : ℕ) (t : ℝ) (ht : t < n) :
      HasDerivAt (assembled F) (deriv (stage F n) t) t := by
    apply ((stages h n).1 t).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with r hr
    exact agrees F n (le_of_lt hr)
  have h₁ : stage F 1 = F 0 := by
    ext t
    simp [stage,Glue.splice]
  refine ⟨fun t => ?_,?_,?_,?_,?_⟩
  · obtain ⟨n,hn⟩ := exists_nat_gt t
    exact (hd n t hn).differentiableAt
  · apply LipschitzWith.of_dist_le_mul
    intro r t
    obtain ⟨n,hn⟩ := exists_nat_gt (max r t)
    rw [(hd n r ((le_max_left r t).trans_lt hn)).deriv,
      (hd n t ((le_max_right r t).trans_lt hn)).deriv]
    exact (stages h n).2.1.dist_le_mul r t
  · rw [agrees F 1 (by norm_num : (0:ℝ) ≤ (↑(1:ℕ):ℝ)),h₁]
    exact (h 0).2.2.1
  · rw [(hd 1 0 (by norm_num)).deriv,h₁]
    exact (h 0).2.2.2.2.1
  · intro i t ht
    have e : stage F i i = (fun r : ℝ => F i (r-i)) i := by
      simp [(stages h i).2.2.1,(h i).2.2.1]
    have e' : (i:ℝ)+t ≤ (↑(i+1:ℕ):ℝ) := by
      push_cast
      exact add_le_add_right ht.2 _
    rw [Physical.cells,agrees F (i+1) e',stage,last e _ (le_add_of_nonneg_right ht.1)]
    simp

theorem sharp (hc : ∀ i, Continuous (P i))
    (hp : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    (heq : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, F i t = Dual.witness P x z i t) (i : ℕ) :
    Physical.error P F x i = Physical.cost P x i := by
  obtain ⟨_,_,_,_,_,_,he⟩ := Primal.piece (hc i) (hp i) (x i) (x (i+1)) (z i) (z (i+1))
  unfold Physical.cost Physical.error
  apply intervalIntegral.integral_congr_ae_restrict
  rw [Set.uIoc_of_le zero_le_one]
  have hi : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc (0:ℝ) 1), t ∈ Set.Ioo (0:ℝ) 1 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hi,he] with t ht hs
  have h : F i =ᶠ[𝓝 t] Dual.witness P x z i := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact heq i r ⟨hr.1.le,hr.2.le⟩
  rw [h.deriv.deriv_eq,Dual.witness,hs,sg]
  split
  · rename_i ht'
    rw [neg_one_mul,abs_of_neg ht']
  · rename_i ht'
    rw [one_mul,abs_of_nonneg (le_of_not_gt ht')]

theorem prescribed (hp : Continuous p) (hq : ∀ t, 0 < p t) (x : Grid.Path) (a b : ℝ) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
      f 0 = a ∧ deriv f 0 = b ∧
      ∀ i, Physical.error (Physical.cells p) (Physical.cells f) x i =
        Physical.cost (Physical.cells p) x i := by
  have hc : ∀ i, Continuous (Physical.cells p i) :=
    fun i => FiniteDual.continuous_cells hp (i+1) i (Nat.lt_succ_self i)
  have hq' : ∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < Physical.cells p i t :=
    fun i t _ => hq (i+t)
  obtain ⟨hd,hl,ha,hb,he⟩ := join (produce hc hq' x a b)
  exact ⟨_,hd,hl,ha,hb,sharp hc hq' he⟩

theorem exists_signal (hp : Continuous p) (hq : ∀ t, 0 < p t) (x : Grid.Path) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
      ∀ i, Physical.error (Physical.cells p) (Physical.cells f) x i =
        Physical.cost (Physical.cells p) x i := by
  obtain ⟨f,hd,hl,_,_,he⟩ := prescribed hp hq x 0 0
  exact ⟨f,hd,hl,he⟩

#print axioms produce
#print axioms stages
#print axioms persists
#print axioms agrees
#print axioms join
#print axioms sharp
#print axioms prescribed
#print axioms exists_signal
end
end Periodic.Attaining
