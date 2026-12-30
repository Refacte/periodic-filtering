import MonoRoot
import Dual
namespace Periodic.MonoGrid
noncomputable section
open Frame Grid Contacts Set
set_option maxHeartbeats 1800000
variable {P : Physical.Cells} {N : ℕ} {D : ℝ} {x z c : Path} {s i : ℕ}

structure Bounds (P : Physical.Cells) (N : ℕ) (x c : Path) : Prop where
  pos : ∀ j, 0 < j → j < N → 0 < c j
  lim : ∀ j, 0 < j → j < N → 0 < B P x (j-1) → x j ≤ c j/4
  following : ∀ j, j+1 < N → x j < 0 → 0 < x (j+1) →
    ∀ b ∈ Ioo (0:ℝ) 1, A P x j = -1/2+b^2 → c (j+1)*b^2/2 ≤ x (j+1)
  central : ∀ j, 0 < j → j+1 < N → 0 < x (j-1) → x j < 0 → 0 < x (j+1) →
    tap P N x j ≤ 0 → ∀ a ∈ Ioo (0:ℝ) 1, ∀ b ∈ Ioo (0:ℝ) 1,
    B P x (j-1) = -1/2+a^2 → A P x j = -1/2+b^2 → c (j+1)*b*(2-a)/2 ≤ x (j+1)
  price : ∀ j, 0 < j → j < N → ∀ q ∈ Icc (0:ℝ) 1, c j*q/2 ≤ x j →
    0 ≤ x (j+1) → 2*q-q^2-1/2 ≤ A P x j

theorem next_nonneg (g : Stationary P N D x z) (h : Lawful P N x)
    (v : Bounds P N x c) (hp : 0 < s) (hn : s < N)
    (hy : 0 < x s) {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (hu : 1/4 < b)
    (eq : B P x (s-1) = 1/2-(1-b)^2) : 0 ≤ x (s+1) := by
  by_contra! h₁
  have p : s+1 < N := lt_of_le_of_ne hn fun e => h₁.ne (g.ends.2 _ e.ge)
  obtain ⟨w,hw,ea,eb⟩ := (h s hn).lr hy h₁
  change A P x s = _ at ea
  change B P x s = _ at eb
  have hs := top g h (by omega) hn.le hy.le
  have wlt : w < 1/2 := by
    by_contra! ht
    have u := pow_le_pow_left₀ (sub_nonneg.mpr hw.2.le) (show 1-w ≤ 1/2 by linarith) 2
    have r := pow_le_pow_left₀ (sub_nonneg.mpr hb.2.le) (show 1-b ≤ 3/4 by linarith) 2
    linarith only [u,r,g.balance s hp hn,ea,eq,hs,(g.box (s-1) (by omega)).2,(g.box (s+1) hn).2]
  have e := g.balance (s+1) (by omega) p
  rw [Nat.add_sub_cancel] at e
  have u := pow_lt_pow_left₀ wlt hw.1.le (by decide : (2:ℕ) ≠ 0)
  have h₂ : 0 < x (s+1+1) := by
    by_contra! hn'
    have he : A P x (s+1) = -1/2 := ((h _ p).neg h₁.le hn').1
    linarith only [e,hs,eb,he,u,Isolate.strict g h (by omega) p,
      (g.box (s+1) hn).2]
  have q : s+1+1 < N := lt_of_le_of_ne p fun he => h₂.ne' (g.ends.2 _ he.ge)
  have ht := top g h (by omega) q.le h₂.le
  obtain ⟨r,hr,ha',hb'⟩ := (h _ p).rl h₁ h₂
  change A P x (s+1) = _ at ha'
  change B P x (s+1) = _ at hb'
  have hh : 3/4 < r^2 := by linarith only [e,hs,eb,ht,u,ha',(g.box (s+1) hn).2]
  have hr' : 1/2 < r := by
    by_contra! hv
    linarith only [hh,pow_le_pow_left₀ hr.1.le hv 2]
  have hh' : 0 < B P x (s+1+1-1) := by
    rw [Nat.add_sub_cancel,hb']
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hr.2.le) (show 1-r ≤ 1/2 by linarith) 2]
  have up := v.lim _ (by omega) q hh'
  have lo := v.following _ q h₁ h₂ r hr ha'
  linarith only [up,lo,mul_lt_mul_of_pos_left hh (v.pos _ (by omega) q),v.pos _ (by omega) q]

theorem bound (g : Stationary P N D x z) (h : Lawful P N x)
    (v : Bounds P N x c) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/10))
    (he : MonoRoot.F t = 0) (hi : i ≤ N) : -t^2 < z i := by
  have ht' := (MonoRoot.location ht he).2.1.1
  by_cases hz : z i < 0
  · obtain ⟨m,n,yl,yr,pl,pr⟩ := Isolate.isolate g h hN hi hz
    have hx := depressed g h hN hi hz
    have hl := h (i-1) (by omega)
    have hh : i-1+1 = i := by omega
    rw [hh] at hl
    obtain ⟨a,ha,e₁,e₂⟩ := hl.lr pl hx
    obtain ⟨b,hb,e₃,e₄⟩ := (h i (by omega)).rl hx pr
    have al : A P x (i-1) = 1/2 - (1-a)^2 := by unfold A; rw [hh];exact e₁
    have bl : B P x (i-1) = -1/2 + a^2 := by unfold B;rw [hh];exact e₂
    have ar : A P x i = -1/2 + b^2 := e₃
    have br : B P x (i+1-1) = 1/2 - (1-b)^2 := by rw [Nat.add_sub_cancel];exact e₄
    have q₁ : -1/2 < B P x (i-1-1) := (h _ (by omega)).posR (by rwa [show i-1-1+1=i-1 by omega])
    have eq₁ := g.balance (i-1) (by omega) (by omega)
    rw [hh] at eq₁
    have eq : 2 * (-z i) = a^2+b^2-1 := by
      linarith only [g.balance i (by omega) (by omega),bl,ar,yl,yr]
    have hu : -z i < (1-a)^2 := by
      linarith only [eq₁,q₁,al,yl,(g.box (i-1-1) (by omega)).2]
    rw [neg_lt]
    apply MonoRoot.depth ht he ha hb eq hu
    by_cases hlb : b ≤ 1/4
    · exact Or.inl hlb
    have low := v.central i (by omega) (by omega) pl hx pr (nonpositive g hi hz) a ha b hb bl ar
    have pos := v.pos (i+1) (by omega) (by omega)
    have ub : b < 1/2 := by
      by_contra! hh'
      have q : 0 < B P x (i+1-1) := by
        rw [br]
        linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hb.2.le) (show 1-b ≤ 1/2 by linarith) 2]
      have gt := mul_lt_mul_of_pos_left (show 1 < 2-a by linarith [ha.2]) hb.1
      linarith only [v.lim (i+1) (by omega) (by omega) q,low,
        mul_lt_mul_of_pos_left (hh'.trans_lt (by linarith : b < b*(2-a))) pos]
    have nn := next_nonneg g h v (by omega) (by omega) pr hb (lt_of_not_ge hlb) br
    have hm : b*(2-a) ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hb.1.le (by linarith [ha.2]),by nlinarith [mul_pos hb.1 ha.1]⟩
    have hpr := v.price (i+1) (by omega) (by omega) _ hm (by linarith only [low]) nn
    have e := g.balance (i+1) (by omega) (by omega)
    rw [br,Nat.add_sub_cancel] at e
    exact Or.inr ⟨hm.2,by linarith only [hpr,e,yr,(g.box (i+1+1) (by omega)).2]⟩
  · linarith

#print axioms next_nonneg
#print axioms bound
end
end Periodic.MonoGrid
