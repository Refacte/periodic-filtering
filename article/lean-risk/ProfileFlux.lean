import ProfileCell
namespace Periodic.ProfileFlux
noncomputable section
open Set Filter ProfileCell
open scoped Topology
set_option maxHeartbeats 2000000

def flux (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  (x n-y n)*(a (x n) (x (n+1)) - a (y n) (y (n+1)))

def balances (x : ℕ → ℝ) : Prop :=
  ∀ n, b (x n) (x (n+1)) + a (x (n+1)) (x (n+2)) = 0

variable {x y : ℕ → ℝ} {M N : ℝ}

theorem subtract (hx : balances x) (hy : balances y) (n : ℕ) :
    flux x y n - flux x y (n+1) = loss (x n) (x (n+1)) (y n) (y (n+1)) := by
  unfold flux loss
  rw [show b (x n) (x (n+1)) = -a (x (n+1)) (x (n+2)) from by linarith [hx n],
    show b (y n) (y (n+1)) = -a (y (n+1)) (y (n+2)) from by linarith [hy n]]
  ring

theorem decreasing (hx : balances x) (hy : balances y) : Antitone (flux x y) := by
  apply antitone_nat_of_succ_le
  intro n
  exact sub_nonneg.mp ((subtract hx hy n).symm ▸ positive _ _ _ _)

theorem bounded (hx : ∀ n, |x n| ≤ M) (hy : ∀ n, |y n| ≤ N) :
    BddBelow (range (flux x y)) := by
  refine ⟨-(M+N),?_⟩
  rintro _ ⟨n,rfl⟩
  have hb (u v : ℝ) : -1/2 ≤ a u v ∧ a u v ≤ 1/2 :=
    ShapeInt.box (cont u v) (continuous_const.sub continuous_id') (fun _ ht =>
      sub_nonneg.mpr ht.2) ShapeInt.weights.1
  have ha : |a (x n) (x (n+1))-a (y n) (y (n+1))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hb (x n) (x (n+1)),hb (y n) (y (n+1))]
  have ht : |x n-y n| ≤ M+N := (abs_sub _ _).trans (add_le_add (hx n) (hy n))
  apply (abs_le.mp _).1
  unfold flux
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans ht

theorem limit_zero (bx : ∀ n, |x n| ≤ M) (by' : ∀ n, |y n| ≤ N)
    (hx : balances x) (hy : balances y) :
    Tendsto (flux x y) atTop (𝓝 0) := by
  let L := ⨅ i, flux x y i
  have h : Tendsto (flux x y) atTop (𝓝 L) := tendsto_atTop_ciInf
    (decreasing hx hy) (bounded bx by')
  let F := fun n => ((x n, x (n+1)), (y n, y (n+1)))
  have cm : IsCompact ((Icc (-M) M ×ˢ Icc (-M) M) ×ˢ (Icc (-N) N ×ˢ Icc (-N) N)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨⟨⟨u,v⟩,⟨w,z⟩⟩,_,φ,hφ,hc⟩ := cm.tendsto_subseq (x:=F) (fun n =>
    ⟨⟨abs_le.mp (bx n),abs_le.mp (bx _)⟩,⟨abs_le.mp (by' n),abs_le.mp (by' _)⟩⟩)
  have xu : Tendsto (fun i => x (φ i)) atTop (𝓝 u) := (continuous_fst.comp continuous_fst).continuousAt.tendsto.comp hc
  have xv : Tendsto (fun i => x (φ i+1)) atTop (𝓝 v) := (continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hc
  have yw : Tendsto (fun i => y (φ i)) atTop (𝓝 w) := (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hc
  have yz : Tendsto (fun i => y (φ i+1)) atTop (𝓝 z) := (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hc
  have aa : Tendsto (fun i => a (x (φ i)) (x (φ i+1))) atTop (𝓝 (a u v)) :=
    pass xu xv (continuous_const.sub continuous_id')
  have ac : Tendsto (fun i => a (y (φ i)) (y (φ i+1))) atTop (𝓝 (a w z)) :=
    pass yw yz (continuous_const.sub continuous_id')
  have ab : Tendsto (fun i => b (x (φ i)) (x (φ i+1))) atTop (𝓝 (b u v)) :=
    pass xu xv continuous_id'
  have ad : Tendsto (fun i => b (y (φ i)) (y (φ i+1))) atTop (𝓝 (b w z)) :=
    pass yw yz continuous_id'
  have hf := (xu.sub yw).mul (aa.sub ac)
  have hf' : L = (u-w)*(a u v-a w z) :=
    tendsto_nhds_unique (h.comp hφ.tendsto_atTop) hf
  have hz : loss u v w z = 0 := by
    rw [← sub_self L]
    refine tendsto_nhds_unique (hf.add ((xv.sub yz).mul (ab.sub ad))) ?_
    exact ((h.comp hφ.tendsto_atTop).sub
      (h.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))).congr'
        (Eventually.of_forall fun i => subtract hx hy (φ i))
  rw [(zero hz).1,sub_self,mul_zero] at hf'
  exact hf' ▸ h

theorem vanishes (bx : ∀ n, |x n| ≤ M) (by' : ∀ n, |y n| ≤ N)
    (hx : balances x) (hy : balances y) (h0 : flux x y 0 ≤ 0) (n : ℕ) :
    flux x y n = 0 := by
  apply le_antisymm ((decreasing hx hy (Nat.zero_le n)).trans h0)
  apply le_of_tendsto (limit_zero bx by' hx hy)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact decreasing hx hy hm

#print axioms subtract
#print axioms decreasing
#print axioms bounded
#print axioms limit_zero
#print axioms vanishes
end
end Periodic.ProfileFlux
