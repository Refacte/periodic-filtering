import Frame

namespace Periodic.Glue
noncomputable section
open Grid Filter
open scoped Topology
set_option maxHeartbeats 2200000

def splice (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x ≤ c then f x else g x

variable {f g : ℝ → ℝ} {c : ℝ}

theorem first (x : ℝ) (hx : x ≤ c) : splice c f g x = f x := if_pos hx

theorem last (h : f c = g c) (x : ℝ) (hx : c ≤ x) : splice c f g x = g x := by
  rcases hx.eq_or_lt with rfl|ht
  · exact (first _ le_rfl).trans h
  · exact if_neg ht.not_ge

theorem match_deriv (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : f c = g c) (e : deriv f c = deriv g c) (x : ℝ) :
    HasDerivAt (splice c f g) (splice c (deriv f) (deriv g) x) x := by
  rcases lt_trichotomy x c with hl|rfl|hr
  · rw [first x hl.le]
    apply (hf x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hl] with t ht
    exact first _ (le_of_lt ht)
  · rw [first x le_rfl]
    have a : HasDerivWithinAt (splice x f g) (deriv f x) (Set.Iic x) x :=
      (hf x).hasDerivAt.hasDerivWithinAt.congr_of_mem (fun t ht => first t ht) (Set.mem_Iic.mpr le_rfl)
    have b : HasDerivWithinAt (splice x f g) (deriv g x) (Set.Ici x) x :=
      (hg x).hasDerivAt.hasDerivWithinAt.congr_of_mem (fun t ht => last h t ht) (Set.mem_Ici.mpr le_rfl)
    rw [← e] at b
    simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ] using a.union b
  · rw [last e x hr.le]
    apply (hg x).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact last h _ (le_of_lt ht)

theorem join_lip (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) (h : f c = g c) :
    LipschitzWith 1 (splice c f g) := by
  have a (x y : ℝ) : dist (f x) (f y) ≤ dist x y := by simpa using hf.dist_le_mul x y
  have b (x y : ℝ) : dist (g x) (g y) ≤ dist x y := by simpa using hg.dist_le_mul x y
  have ab (x y : ℝ) (hx : x ≤ c) (hy : c ≤ y) : dist (f x) (g y) ≤ dist x y := by
    calc
      _ ≤ dist (f x) (f c) + dist (f c) (g y) := dist_triangle _ _ _
      _ = dist (f x) (f c) + dist (g c) (g y) := by rw [h]
      _ ≤ dist x c + dist c y := add_le_add (a x c) (b c y)
      _ = dist x y := by
        rw [Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx),
          abs_of_nonpos (sub_nonpos.mpr hy),abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
        ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  rcases le_total x c with hx|hx <;> rcases le_total y c with hy|hy
  · rw [first x hx,first y hy];exact a _ _
  · rw [first x hx,last h y hy];exact ab _ _ hx hy
  · rw [last h x hx,first y hy,dist_comm,dist_comm x];exact ab _ _ hy hx
  · rw [last h x hx,last h y hy];exact b _ _

theorem shift (hg : Differentiable ℝ g) (hl : LipschitzWith 1 (deriv g)) (c : ℝ) :
    Differentiable ℝ (fun t : ℝ => g (t-c)) ∧
    LipschitzWith 1 (deriv (fun t : ℝ => g (t-c))) ∧
    ∀ t, deriv (fun t : ℝ => g (t-c)) t = deriv g (t-c) := by
  have hd (t : ℝ) : HasDerivAt (fun t => g (t-c)) (deriv g (t-c)) t := by
    simpa only [mul_one] using
      (hg (t-c)).hasDerivAt.comp t ((hasDerivAt_id' t).sub_const c)
  refine ⟨fun t => (hd t).differentiableAt,?_,fun t => (hd t).deriv⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [(hd x).deriv,(hd y).deriv]
  simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using hl.dist_le_mul (x-c) (y-c)

variable {N : ℕ} {F : Physical.Cells} {z v : Path}

def CellsOK (N : ℕ) (F : Physical.Cells) (z v : Path) :=
  ∀ i < N, Differentiable ℝ (F i) ∧ LipschitzWith 1 (deriv (F i)) ∧
    F i 0 = z i ∧ F i 1 = z (i+1) ∧ deriv (F i) 0 = v i ∧ deriv (F i) 1 = v (i+1)

theorem build (hn : 1 ≤ N) (h : CellsOK N F z v) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
      (∀ i < N, ∀ t ∈ Set.Icc (0:ℝ) 1, f ((i:ℝ)+t) = F i t) ∧
      f (N:ℝ) = z N ∧ deriv f (N:ℝ) = v N := by
  induction N, hn using Nat.le_induction with
  | base =>
    obtain ⟨hd,hl,_,he,_,hv⟩ := h 0 (by omega)
    refine ⟨F 0,hd,hl,?_,by simpa using he,by simpa using hv⟩
    intro i hi t _
    have := show i = 0 by omega
    simp [this]
  | succ n hn ih =>
    obtain ⟨f,hf,hfl,hc,h0,h1⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨hd,hl,ha,hb,hu,hv⟩ := h n (by omega)
    let g (x : ℝ) := F n (x-n)
    obtain ⟨hg,hgl,he⟩ := shift hd hl n
    have e : f n = g n := by simp [g,h0,ha]
    have de : deriv f n = deriv g n := by unfold g; rw [he,h1,sub_self,hu]
    have j := match_deriv hf hg e de
    have jd : deriv (splice n f g) = splice n (deriv f) (deriv g) := funext fun t => (j t).deriv
    refine ⟨splice n f g,fun t => (j t).differentiableAt,?_,?_,?_,?_⟩
    · rw [jd];exact join_lip hfl hgl de
    · intro i hi t ht
      by_cases hi' : i < n
      · have hi'' : (i:ℝ)+1 ≤ n := by exact_mod_cast (show i+1 ≤ n from hi')
        rw [first _ (show (i:ℝ)+t ≤ n by linarith [ht.2])]
        exact hc i hi' t ht
      · have hi'' : i = n := by omega
        subst i
        rw [last e _ (le_add_of_nonneg_right ht.1)]
        simp [g]
    · rw [Nat.cast_add,Nat.cast_one,last e _ (by linarith)]
      simpa [g] using hb
    · rw [Nat.cast_add,Nat.cast_one,jd,last de _ (by linarith)]
      unfold g
      rw [he]
      simpa using hv

theorem exists_signal {N : ℕ} (hn : 1 ≤ N) {F : Physical.Cells} {z v : Grid.Path}
    (h : ∀ i < N, Differentiable ℝ (F i) ∧ LipschitzWith 1 (deriv (F i)) ∧
      F i 0 = z i ∧ F i 1 = z (i+1) ∧ deriv (F i) 0 = v i ∧ deriv (F i) 1 = v (i+1)) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
      (∀ i < N, ∀ t ∈ Set.Icc (0:ℝ) 1, f ((i:ℝ)+t) = F i t) ∧
      (∀ i : ℕ, i ≤ N → f i = z i) := by
  obtain ⟨f,hf,hl,he,hz,_⟩ := build hn (F:=F) (z:=z) (v:=v) h
  refine ⟨f,hf,hl,he,?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · exact hz
  · simpa using (he i hi 0 ⟨le_rfl,zero_le_one⟩).trans (h i hi).2.2.1

#print axioms first
#print axioms last
#print axioms match_deriv
#print axioms join_lip
#print axioms shift
#print axioms build
#print axioms exists_signal
end
end Periodic.Glue
