import Theory
import BulkSpec
namespace Periodic.Control
noncomputable section
open Setup Grid Theory Regularity
set_option maxHeartbeats 2000000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k j : ℕ} {b : Bool}

def jets (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k : ℕ) : Prop :=
  ∀ j, reg b k j → 0 < A (slow s l) a l b k j →
    Nonempty (Bulk.Jet (slow s l) a l b k j)
def ends (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k : ℕ) : Prop :=
  ∀ j, ¬reg b k (j+1) → A (slow s l) a l b k j ≤ terminal s a l b k j

theorem expansion (t : Bulk.Jet s a l b k j) (hp : 0 < A s a l b k j) :
    |A s a l b k (j+1) - A s a l b k j * (1+v s a l b k j)| ≤ 512*T s a l b k j ∧
    (∀ y ∈ Set.Ioo (0:ℝ) 1, |Physical.cells (prof s a l b k) j y -
      A s a l b k j * (1+v s a l b k j*y)| ≤ 512*T s a l b k j) ∧
    4*A s a l b k j ≤ 5*A s a l b k (j+1) := by
  have h0 : t.W 0 = A s a l b k j := by rw [t.val 0 ⟨le_rfl,zero_le_one⟩,add_zero]; rfl
  have h1 : t.W 1 = A s a l b k (j+1) := by
    rw [t.val 1 ⟨zero_le_one,le_rfl⟩]; simp [A]
  have eq : t.P 0 = A s a l b k j * v s a l b k j := by
    rw [t.left,v,mul_div_cancel₀ _ hp.ne']
  have u := Local.density_line t.cell h0 eq t.bound (Or.inr rfl)
  rw [h1,mul_one] at u
  refine ⟨u,?_,?_⟩
  · intro y hy
    have e := Local.density_line t.cell h0 eq t.bound (.inl hy)
    rw [t.val _ ⟨hy.1.le,hy.2.le⟩] at e
    exact e
  · linarith only [(abs_le.mp u).1, t.small,hp,
      mul_le_mul_of_nonneg_left (abs_le.mp t.vel).1 hp.le]

theorem ratio (hj : jets s a l b k) (h : reg b k j)
    (hn : 0 ≤ A (slow s l) a l b k (j+1)) :
    4*A (slow s l) a l b k j ≤ 5*A (slow s l) a l b k (j+1) := by
  by_cases hp : 0 < A (slow s l) a l b k j
  · obtain ⟨t⟩ := hj j h hp
    exact (expansion t hp).2.2
  · linarith

theorem slow_taylor (t : Bulk.Jet s a l b k j) (hp : 0 < A s a l b k j) :
    |v s a l b k j - v s a l b k (j+1)| ≤ 8*(512*T s a l b k j)/A s a l b k j := by
  have e := expansion t hp
  have hp' : 0 < A s a l b k (j+1) := by linarith only [hp,e.2.2]
  have u := Local.slope_variation t.cell t.bound (Or.inr rfl)
  have h1 : t.P 1 = A s a l b k (j+1) * v s a l b k (j+1) := by
    rw [t.right,v,mul_div_cancel₀ _ hp'.ne',Nat.cast_add,Nat.cast_one]
  have h0 : t.P 0 = A s a l b k j * v s a l b k j := by
    rw [t.left,v,mul_div_cancel₀ _ hp.ne']
  rw [h1,h0] at u
  exact (Local.normalized_slopes hp t.square t.small e.1 u).2.2

theorem funding (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hj : jets s a l b k) (edge : ends s a l b k)
    (hp : 0 < A (slow s l) a l b k j) (t : Bulk.Jet (slow s l) a l b k j) (hjk : k ≤ j) :
    ∃ y τ : ℝ, q s a l b k (j+1) = -y/16 ∧
      8*(512*T (slow s l) a l b k j)/A (slow s l) a l b k j ≤ τ ∧ τ ≤ 1/16384 ∧
      |v (slow s l) a l b k j-y| ≤ τ ∧
      307200*A (slow s l) a l b k j*τ^2 + 2*(G s a l j/8) ≤ r s a l b k j := by
  let m₀ := A (slow s l) a l b k j
  let B := T (slow s l) a l b k j
  let δ := 8*(512*B)/m₀
  have hd : δ ≤ 1/16384 := by
    unfold δ B m₀
    rw [div_le_iff₀ hp]
    linarith only [t.small]
  have hg : 0 ≤ G s a l j := positive (s:=fast s l) (fun i hi => ha i (fast_le _ _ hi)) _ _
  have ht : 0 ≤ terminal s a l b k j := by
    have ht : 0 ≤ Bank.total s a l := Finset.sum_nonneg fun i hi =>
      div_nonneg (ha i hi) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl i hi).le))
    unfold terminal H
    split <;> positivity
  have id : r s a l b k j = 307200*m₀*δ^2 + (8*G s a l j + 16*terminal s a l b k j) := by
    change L * (B^2/m₀) + extra s a l b k j = _
    have hn : m₀ ≠ 0 := hp.ne'
    unfold L δ extra
    field_simp
    ring
  rw [id]
  by_cases early : reg b k (j+1)
  · have h' : 0 < A (slow s l) a l b k (j+1) := by
      linarith only [hp,(expansion t hp).2.2]
    obtain ⟨u⟩ := hj (j+1) early h'
    refine ⟨v (slow s l) a l b k (j+1),δ,?_,le_rfl,hd,slow_taylor t hp,?_⟩
    · unfold q
      rw [if_pos ⟨by omega,early,u.vel⟩]
    · change 307200*m₀*δ^2 + _ ≤ _
      linarith only [hg,ht]
  · refine ⟨0,1/16384,?_,hd,le_rfl,by simpa using t.vel,?_⟩
    · simp [q,early]
    · change 307200*m₀*(1/16384)^2 + _ ≤ _
      have he : m₀ ≤ terminal s a l b k j := edge j early
      have hn : 0 ≤ m₀ := hp.le
      linarith only [he,ht,hg,mul_nonneg hn (sq_nonneg δ)]

theorem compare (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hj : jets s a l b k) (edge : ends s a l b k) (h : reg b k j)
    (hp : 0 < A (slow s l) a l b k j) (hjk : k ≤ j) (hk : 1 ≤ k) (D : ℝ) :
    Nonempty (Interior (book ha hl b hk D) j (r s a l b k j)) := by
  let S := slow s l
  let p := prof s a l b k
  let f := prof S a l b k
  let X := A S a l b k j
  let Y := A S a l b k (j+1)
  let T₀ := 512*T S a l b k j
  let x := 3/32 * X
  let z := 3/32 * Y
  obtain ⟨t⟩ := hj j h hp
  have e := expansion t hp
  obtain ⟨y,τ,hq,ht,hu,hv,hr⟩ := funding ha hl hj edge hp t hjk
  have hx : 0 < X := hp
  have hT : T₀ ≤ X*τ := by
    have v : 8*T₀ ≤ τ*X := (div_le_iff₀ hx).mp ht
    have hz : 0 ≤ T₀ := (abs_nonneg _).trans e.1
    linarith
  have he : |Y-X*(1+v S a l b k j)| ≤ T₀ := e.1
  have hs : X*(v S a l b k j)^2 ≤ T₀ := t.square
  have hm : Y ≤ X := mono (s:=S) (fun _ hi => ha _ (slow_le _ _ hi))
    (fun _ hi => hl _ (slow_le _ _ hi)) b k (by exact_mod_cast Nat.le_succ j : (j:ℝ) ≤ ↑(j+1:ℕ))
  have hkf := kernel (cont S a l b k) j x z
  have hkp := kernel (cont s a l b k) j x z
  have h1 := Physical.values (Physical.cells f j) x z
  have h2 := Physical.values (Physical.cells p j) x z
  refine ⟨⟨_,_,_,K p j x z,hkf,hkp.cont,v S a l b k j,y,τ,hx,?_,?_,?_,hu,hv,?_,?_,
     he.trans hT,?_,?_,hq,?_,?_⟩⟩
  · change X ≤ 2*Y
    have hxy : 4*X ≤ 5*Y := e.2.2
    linarith only [hxy,hx]
  · change Y ≤ 2*X
    linarith only [hm,hx]
  · exact (mul_le_mul_iff_right₀ hx).mp (hs.trans hT)
  · apply h1.1.trans
    change 3/32*X = 3*X/32
    ring
  · apply h1.2.trans
    change 3/32*Y = 3*Y/32
    ring
  · exact fun t ht => (e.2.1 t ht).trans hT
  · exact if_pos ⟨hjk,h,t.vel⟩
  · exact fun u v => represent p j x z u v
  · have hb : Local.normCell (fun t => K p j x z t - K f j x z t) 0 0 ≤ G s a l j/8 := by
      apply Local.fast hkp hkf (h2.1.trans h1.1.symm) (h2.2.trans h1.2.symm)
      intro z hz
      have g := between ha hl b k j (show (j:ℝ) ≤ j+z by linarith [hz.1])
      unfold Physical.cells S
      rw [abs_of_nonneg (sub_nonneg.mpr g.1)]
      linarith only [g.2]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))) hr

#print axioms expansion
#print axioms ratio
#print axioms slow_taylor
#print axioms funding
#print axioms compare
end
end Periodic.Control
