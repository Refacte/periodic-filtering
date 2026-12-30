import Edges
import Density
import Allowance

open Periodic.Grid Periodic.Shell Periodic.Edges Periodic.Bank Periodic.Allowance
namespace Periodic.Regularity
noncomputable section
set_option maxHeartbeats 1200000

/-- On an interior cell K is the slow kernel at the reference heights.
F includes also the fast part at those heights. -/
structure Interior (d : Data) (j : ℕ) (r : ℝ) where
  K : ℝ → ℝ
  D : ℝ → ℝ
  W : ℝ → ℝ
  F : ℝ → ℝ
  slow : Local.Cell K D W
  cont : Continuous F
  a : ℝ
  b : ℝ
  τ : ℝ
  pos : 0 < d.density j
  near : d.density j ≤ 2*d.density (j+1)
  far : d.density (j+1) ≤ 2*d.density j
  slope : a^2 ≤ τ
  small : τ ≤ 1/16384
  diff : |a-b| ≤ τ
  left : K 0 = 3*d.density j/32
  right : K 1 = 3*d.density (j+1)/32
  scale : |d.density (j+1)-d.density j*(1+a)| ≤ d.density j*τ
  linear : ∀ t ∈ Set.Ioo (0:ℝ) 1, |W t-d.density j*(1+a*t)| ≤ d.density j*τ
  price : d.price j = -a/16
  nextPrice : d.price (j+1) = -b/16
  represented : ∀ u v, d.cell j u v = Local.normCell F (u-ideal d j) (v-ideal d (j+1))
  remainder : 307200*d.density j*τ^2 + 2*Local.normCell (fun t => F t - K t) 0 0 ≤ r

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {L M : ℝ} {k j : ℕ} {r : ℝ} {d : Data}

/-- On ordinary cells replace all normalized Taylor tests by bounds on
the derivatives of the unnormalized comparison density. At the final
suppressed price the more flexible Interior interface still applies. -/
theorem interior_of_derivatives {K D W P Q F : ℝ → ℝ} {u v T : ℝ}
    (g : Local.Cell K D W) (w : Local.Cell W P Q)
    (ha : 0 < d.density j) (hu : d.density j*u^2 ≤ T) (ht : T ≤ d.density j/131072)
    (h0 : K 0 = 3*d.density j/32) (h1 : K 1 = 3*d.density (j+1)/32)
    (w0 : W 0 = d.density j) (w1 : W 1 = d.density (j+1))
    (p0 : P 0 = d.density j*u) (p1 : P 1 = d.density (j+1)*v)
    (hT : ∀ t ∈ Set.Ioo (0:ℝ) 1, |Q t| ≤ T)
    (hp : d.price j = -u/16) (hq : d.price (j+1) = -v/16)
    (hf : Continuous F)
    (hrep : ∀ y z, d.cell j y z = Local.normCell F (y-ideal d j) (z-ideal d (j+1)))
    (hr : 19660800*T^2/d.density j + 2*Local.normCell (fun t => F t - K t) 0 0 ≤ r) :
    Nonempty (Interior d j r) := by
  have he := Local.density_line w w0 p0 hT (Or.inr rfl)
  have hv := Local.slope_variation w hT (Or.inr rfl)
  rw [w1,mul_one] at he
  rw [p1,p0] at hv
  obtain ⟨lo,hi,diff⟩ := Local.normalized_slopes ha hu ht he hv
  have hτ : u^2 ≤ 8*T/d.density j := by
    rw [le_div_iff₀ ha]
    linarith [le_trans (abs_nonneg _) he]
  have hτ' : 8*T/d.density j ≤ 1/16384 := by rw [div_le_iff₀ ha]; linarith
  have hTa : T ≤ d.density j*(8*T/d.density j) := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne']
    linarith [le_trans (abs_nonneg _) he]
  refine ⟨⟨K,D,W,F,g,hf,u,v,8*T/d.density j,ha,lo,hi,hτ,hτ',diff,h0,h1,
    he.trans hTa,(fun t h => (Local.density_line w w0 p0 hT (.inl h)).trans hTa),
    hp,hq,hrep,?_⟩⟩
  rw [show 307200*d.density j*(8*T/d.density j)^2=19660800*T^2/d.density j by field_simp; ring]
  exact hr

theorem bulk (g : Interior d j r) (x : Path) :
    pair d j x / 256 - r ≤ center d j x ∧ center d j x ≤ 257 * pair d j x + r := by
  let u := deviation d x j
  let v := deviation d x (j+1)
  have hh := Local.regular g.slow g.pos g.near g.far g.slope g.small g.diff
    g.left g.right g.scale g.linear u v
  have e := abs_le.mp (Local.perturb g.cont g.slow.cont u v)
  have f := abs_le.mp (Local.perturb g.cont g.slow.cont 0 0)
  have b : center d j x = Local.normCell g.F u v - Local.normCell g.F 0 0 -
      (-g.a/16)*u + (-g.b/16)*v := by
    unfold center Grid.line
    rw [g.represented,g.represented,sub_self,sub_self,g.price,g.nextPrice]
    rfl
  rw [b]
  change (Local.phi (d.density j) u + Local.phi (d.density (j+1)) v)/256 - r ≤ _ ∧
    _ ≤ 257*(Local.phi (d.density j) u + Local.phi (d.density (j+1)) v)+r
  constructor <;> linarith only [hh.1,hh.2,e.1,e.2,f.1,f.2,g.remainder]

structure Outside (d : Data) (j : ℕ) (r : ℝ) where
  K : ℝ → ℝ
  cont : Continuous K
  flat : d.price j = 0
  flat' : d.price (j+1) = 0
  represented : ∀ u v, d.cell j u v = Local.normCell K u v
  nn : 0 ≤ Local.normCell K 0 0
  cost : 4*(Local.normCell K 0 0 + d.density j + d.density (j+1)) ≤ r

theorem boundary (g : Outside d j r) (x : Path) :
    pair d j x / 256 - r ≤ center d j x ∧ center d j x ≤ 257 * pair d j x + r := by
  refine terminal ⟨_,g.nn,g.flat,g.flat',?_,g.cost⟩ x
  intro u v
  rw [g.represented]
  exact Local.chord g.cont u v

/-- Analytic interface. No lower or upper cost comparison, finite
shell recurrence, or tail error estimate is supplied by the caller. -/
structure Sites (s : Finset ι) (a l : ι → ℝ) (d : Data) (k : ℕ) (L M : ℝ) where
  errors : Majorant s a l k L M
  width : 0 ≤ d.width
  clip : d.width ≤ 1/8
  sums : ∀ v, Summable v → Summable (row d v)
  site : ∀ j ≥ k, Nonempty (Interior d j (errors.r j)) ∨ Nonempty (Outside d j (errors.r j))
  tap : ∀ j ≥ k, margin d j (errors.r j + errors.r (j+1))

theorem bounds (g : Sites s a l d k L M) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hl : ∀ i ∈ s, 0 < l i) (hk : 2 ≤ k) (hL : 0 ≤ L) :
    Nonempty (Bounds d k (1/256) 257 ((3352*L+M)*total s a l/(k:ℝ)^4)) := by
  have h := allowance g.errors ha hl hk hL
  have hh (x : Path) (i : ℕ) (hi : k ≤ i) :
      pair d i x / 256 - g.errors.r i ≤ center d i x ∧
      center d i x ≤ 257 * pair d i x + g.errors.r i := by
    rcases g.site i hi with ⟨⟨b⟩⟩ | ⟨⟨b⟩⟩
    · exact bulk b x
    · exact boundary b x
  refine ⟨⟨by norm_num,by norm_num,g.width,g.sums,g.errors.r,g.errors.pos,h.1,h.2,?_,?_,?_⟩⟩
  · intro x i hi
    change 1/256 * pair d i x - g.errors.r i ≤ center d i x
    linarith only [(hh x i hi).1]
  · exact fun x i hi => (hh x i hi).2
  · intro x i hi
    rw [add_assoc]
    exact charge g.clip (g.tap i hi) (add_nonneg (g.errors.pos _) (g.errors.pos _)) x

#print axioms interior_of_derivatives
#print axioms bulk
#print axioms boundary
#print axioms bounds
end
end Periodic.Regularity

