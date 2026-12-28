import Layers118
namespace Filter119.Cubic
open Filter118.Layers
variable {E : Type*} [AddCommGroup E]

-- After preconditioning, B and C need not be symmetric.
theorem solve (F : ℕ → AddSubgroup E) (a : E)
    (B : E →+ E →+ E) (C : E →+ E →+ E →+ E)
    (ha : a ∈ F 1)
    (down : ∀ i j, i ≤ j → ∀ v ∈ F j, v ∈ F i)
    (kill : ∀ i, 4 ≤ i → ∀ v ∈ F i, v = 0)
    (hb : ∀ i j, ∀ x ∈ F i, ∀ y ∈ F j, B x y ∈ F (i+j))
    (hc : ∀ i j k, ∀ x ∈ F i, ∀ y ∈ F j, ∀ z ∈ F k, C x y z ∈ F (i+j+k)) :
    let b := B a a
    let u := a + b + B a b + B b a + C a a a
    let T := fun x => a + B x x + C x x x
    u ∈ F 1 ∧ T u = u ∧ (∀ v ∈ F 1, T v = v → v = u) := by
  let T := fun x => a + B x x + C x x x
  have mt : ∀ x ∈ F 1, T x ∈ F 1 := by
    intro x hx
    exact (F 1).add_mem ((F 1).add_mem ha (down 1 2 (by decide) _ (hb 1 1 x hx x hx)))
      (down 1 3 (by decide) _ (hc 1 1 1 x hx x hx x hx))
  have inc : ∀ x ∈ F 1, ∀ y ∈ F 1, ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      x-y ∈ F i → T x - T y ∈ F (i+1) := by
    intro x hx y hy i _ _ hd
    have h := lift_pair F B (fun j u hu v hv => ⟨hb j 1 u hu v hv,
       by rw [Nat.add_comm];exact hb 1 j v hv u hu⟩) i x y hx hy hd
    have eq : T x - T y = B x x - B y y +
      (C (x-y) x x + C y (x-y) x + C y y (x-y)) := by
      simp only [T,map_sub,AddMonoidHom.sub_apply]
      abel
    rw [eq]
    apply (F (i+1)).add_mem h
    exact (F (i+1)).add_mem ((F (i+1)).add_mem
        (down _ _ (Nat.le_succ _) _ (hc i 1 1 _ hd x hx x hx))
        (down (i+1) (1+i+1) (by omega) _ (hc 1 i 1 y hy _ hd x hx)))
      (down (i+1) (1+1+i) (by omega) _ (hc 1 1 i y hy y hy _ hd))
  have h := finite F T mt (kill 4 le_rfl) inc
  let b := B a a
  let c := C a a a
  have h2 : b ∈ F 2 := hb 1 1 _ ha _ ha
  have h3 : c ∈ F 3 := hc 1 1 1 _ ha _ ha _ ha
  have h0 : T 0 = a := by simp [T]
  have h1 : T a = a+b+c := rfl
  have h4 : T (a+b+c) = T (a+b) := by
    apply sub_eq_zero.mp
    apply kill 4 le_rfl
    apply inc _ (by rw [← h1]; exact mt a ha) _
      ((F 1).add_mem ha (down 1 2 (by decide) b h2)) 3 (by decide) (by decide)
    simpa only [add_sub_cancel_left] using (show c ∈ F 3 from h3)
  have hab := (F 1).add_mem ha (down 1 2 (by decide) b h2)
  have ec : C (a+b) (a+b) (a+b) = C a a a := by
    have x := kill 4 le_rfl _ (hc 2 1 1 b h2 _ hab _ hab)
    have y := kill 4 le_rfl _ (hc 1 2 1 a ha b h2 _ hab)
    have z := kill 4 le_rfl _ (hc 1 1 2 a ha a ha b h2)
    rw [map_add C a b, AddMonoidHom.add_apply, AddMonoidHom.add_apply, x, add_zero,
        map_add (C a) a b, AddMonoidHom.add_apply, y, add_zero, map_add, z, add_zero]
  have eb := kill 4 le_rfl _ (hb 2 2 b h2 b h2)
  have eval : T (T (T 0)) = a + b + B a b + B b a + C a a a := by
    rw [h0,h1,h4]
    unfold T
    rw [ec,map_add B a b, AddMonoidHom.add_apply,map_add (B a),map_add (B b),eb]
    change a + (b + B a b + (B b a + 0)) + C a a a = _
    abel
  dsimp only at h
  rw [eval] at h
  exact h

#print axioms solve
end Filter119.Cubic
