import ArcReference
import ArcOrigin

namespace Periodic.ArcObstruction
noncomputable section
open Set ArcSigns ArcReference Physical
set_option maxHeartbeats 2900000

variable {p K D L F : ℝ → ℝ} {x z T E : ℕ → ℝ} {U B a b d : ℝ}

theorem compare (ref : Profile U B T E) (hn : p 0=1) (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u)
    (hm : AntitoneOn p (Ici 0)) (hc : Continuous p) (c : ConvexOn ℝ (Ici (-2:ℝ)) p)
    (g : ArcPhysical.Chain p x z) (hx : 0 < x 0)
    (neg : ∀ j, ∃ u ∈ Ioo (0:ℝ) 1, ArcSecant.K p x j u < 0)
    (left : Local.Cell K D (fun u => p (u-2))) (right : Local.Cell L F (fun u => p (u-1)))
    (join : K 1 = L 0) (jump : D 1 ≤ F 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ka : K a=0) (lb : L (1-b)=0) (matchEnd : L 1=x 0/2)
    (prod : 0.23621 ≤ T 0*(1-E 0)) (top : 0.40808 ≤ (1-T 0)^2-(E 0)^2)
    (uu : T 0*(1-E 0) < (2-a)*b) (vv : 1.256 ≤ 2-a+b)
    (ww : (1-T 0)^2-(E 0)^2 < 2*b-b^2+d)
    (bal : Frame.left (cells p 0) (x 0/2) (x 1/2) + (-1/2+2*b-b^2) = -d) :
    False := by
  have all (j : ℕ) : ∃ t e, Arcs (cells p j) (x j) (x (j+1)) t e :=
    arcs (by unfold cells;fun_prop) (neg j)
  choose t e he using all
  have m := (moments (show Continuous (cells p 0) by unfold cells;fun_prop)
    (fun u hu => hp _ (mem_Ici.mpr (add_nonneg (Nat.cast_nonneg _) hu.1.le))) (he 0)).1
  have hl : 0 ≤ 1-p 1 := by
    have ht := hm (show (0:ℝ) ∈ Ici 0 by norm_num) (show (1:ℝ) ∈ Ici 0 by norm_num) zero_le_one
    linarith only [hn,ht]
  have cn : ConvexOn ℝ (Ici 0) p :=
    c.subset (Ici_subset_Ici.mpr (by norm_num)) (convex_Ici _)
  refine ArcOrigin.excludes hn hp hm hc cn rfl hl g hx he ref.flat ref.init ref.term
    prod top (by linarith only [ww,bal,m]) ?_
  intro hy
  exact ArcStart.strict uu vv hl (ArcCentral.comparison hc c hn rfl left right join jump ha hb
    ka lb matchEnd (by simpa only [show cells p 0=p by ext u; simp [cells]] using he 0) hx.le hy.le) prod

#print axioms compare
end
end Periodic.ArcObstruction
