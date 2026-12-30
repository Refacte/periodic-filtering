import ArcEntry
import ArcWindow

namespace Periodic.ArcAssembly
noncomputable section
open ArcDensity ArcContact ArcRatio ArcWindow
set_option maxHeartbeats 2400000

variable {q x z t e T E : ℕ → ℝ} {ℓ : ℝ}

/-- Reference arcs away from the first knot. The first knot is
controlled separately by the boundary problem. -/
structure Flat (T E : ℕ → ℝ) : Prop where
  initial : ∀ j, 0.22 ≤ T (j+1) ∧ T (j+1) ≤ 0.27
  terminal : ∀ j, 0.245 ≤ E j ∧ E j ≤ 0.255
  balance : ∀ j, (1-T (j+1))^2=T j^2+2*E j-E j^2+E (j+1)^2
  common : ∀ j, T (j+1)*(1-E (j+1))=E j*(1-T j)

/-- The comparison contradiction from normalized local contacts,
positive-triple secants, flat reference arcs and the entry estimates. -/
theorem excludes (h : Shape q ℓ) (w : Contact q x z t e) (s : Secants q x t e)
    (ha : 0 < x 0) (hb : 0 < x 1) (ref : Flat T E)
    (ent : ArcEntry.Entry ℓ (t 0) (e 0) (T 0) (E 0)) : False := by
  obtain ⟨hx,hr⟩ := ArcEntry.gap ent
  apply ArcBoxes.excludes (k:=fun j => factor (t j) (e j) (t (j+1)) (e (j+1)))
    (nonnegative h) hx hr
  intro j hj
  have hn : ((j+1:ℕ):ℝ)*ℓ ≤ 0.25 := by push_cast; linarith only [hj,h.small]
  have hi : (j:ℝ)*ℓ ≤ 0.25 := by linarith only [hj]
  have ht := initialArcs h w s ha hb ⟨ent.tl,ent.th⟩ hi
  have ht' := initialArcs h w s ha hb ⟨ent.tl,ent.th⟩ hn
  have m := localStep h w s ha hb hi
  have he := (advance m ht).1
  have he' := (advance (localStep h w s ha hb hn) ht').1
  obtain ⟨prod,flo,_⟩ := ratio m ht
  obtain ⟨fhi,ff⟩ := sharpen m ht he'.le
  refine ⟨ht,⟨he.le,m.eh⟩,ht',⟨he'.le,m.bh⟩,?_,ref.terminal _,ref.initial _,
    ref.terminal _,⟨flo,by linarith only [fhi,tight h hj]⟩,?_,m.balance,ref.balance _,prod,ref.common _⟩
  · cases j with
    | zero => constructor <;> linarith only [ent.Tl,ent.Th,ent.th]
    | succ n =>
      have b := ref.initial n
      exact ⟨b.1,by linarith only [b.2,ht.2]⟩
  · intro hj₀
    subst j
    have hm : e 0 ≤ 0.249 := (ArcEntry.direction ent).le.trans ent.Eh
    rw [zero h] at ff
    exact ⟨ent.tl,ent.th,hm,ff ent.tl hm h.small⟩

#print axioms excludes
end
end Periodic.ArcAssembly
