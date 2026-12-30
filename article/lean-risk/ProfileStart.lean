import ProfileFaces
import ProfileList
namespace Periodic.ProfileStart
noncomputable section
open ProfileCell ProfileUnique ProfileFormula ProfileD ProfileList Set
set_option maxHeartbeats 2600000

def u : ℝ := 0.0261537159354436063633165852
def w : ℝ := 0.0261537159354436063633169852

theorem ulo : 0.2301987157395086111006563656 ≤ root u := by
  apply Real.le_sqrt_of_sq_le
  norm_num [u]

theorem uhi : root u ≤ 0.2301987157395086111006563657 := by
  apply Real.sqrt_le_iff.mpr
  norm_num [u]

theorem wlo : 0.2301987157395086111006581486 ≤ root w := by
  apply Real.le_sqrt_of_sq_le
  norm_num [w]

theorem whi : root w ≤ 0.2301987157395086111006581487 := by
  apply Real.sqrt_le_iff.mpr
  norm_num [w]

theorem ledge : v (L 0) ≤ start u := by
  rw [show L 0 = 2362192675596636503869986716 by decide +kernel]
  have h := ulo
  unfold start v
  unfold u at *
  linarith only [h]

theorem hedge : start w ≤ v (H 0) := by
  rw [show H 0 = 2362192675596636503870005935 by decide +kernel]
  have h := whi
  unfold start v
  unfold w at *
  linarith only [h]

theorem expand {t : ℝ} (ht : 0 ≤ t) : boundary t = 2*root t-2*t-1/2 := by
  have hs : root t ^ 2 = 2*t+t^2 := Real.sq_sqrt (by positivity)
  unfold boundary
  linarith only [hs]

theorem lower : ProfileFaces.F u (v (H 1)) ≤ 0 := by
  let x : ℝ := 0.2362192675596636503869986718
  let y : ℝ := 0.1705521317648409580172788036
  let g : ℝ := 0.4367715353299553870836950638
  have e : v (H 1) = y := by
    rw [show H 1 = 1705521317648409580172788036 by decide +kernel]
    norm_num [v,y]
  have hx : start u ≤ x := by
    have h := uhi
    unfold start x
    unfold u at *
    linarith only [h]
  have hg : g ≤ width x y := by
    apply Real.le_sqrt_of_sq_le
    norm_num [x,y,g]
  have ha := (ProfileOrder.mono hx (le_refl y)).1
  rw [(explicit (by constructor <;> norm_num [x] : x ∈ Ioo (0:ℝ) (1/4))
    (by constructor <;> norm_num [y])).1] at ha
  unfold ProfileFaces.F
  rw [e,expand (by norm_num [u])]
  have he := mul_le_mul_of_nonneg_left hg (by norm_num [x,y] : 0 ≤ 1-x+y)
  have ht : 2*root u-2*u ≤ (1-x+y)*g := by
    have h := uhi
    unfold x y g
    unfold u at *
    linarith only [h]
  have helper (A B C r t : ℝ) (h1 : A ≤ 1/2-B) (h2 : C ≤ B) (h3 : 2*r-2*t ≤ C) :
      A+(2*r-2*t-1/2) ≤ 0 := by linarith
  exact helper _ _ _ _ _ ha he ht

theorem upper : 0 ≤ ProfileFaces.F w (v (L 1)) := by
  let x : ℝ := 0.2362192675596636503870005933
  let y : ℝ := 0.1705521317648409580172768036
  let g : ℝ := 0.4367715353299553870836958332
  have e : v (L 1) = y := by
    rw [show L 1 = 1705521317648409580172768036 by decide +kernel]
    norm_num [v,y]
  have hx : x ≤ start w := by
    have h := wlo
    unfold start x
    unfold w at *
    linarith only [h]
  have hg : width x y ≤ g := by
    apply Real.sqrt_le_iff.mpr
    norm_num [x,y,g]
  have ha := (ProfileOrder.mono hx (le_refl y)).1
  rw [(explicit (by constructor <;> norm_num [x] : x ∈ Ioo (0:ℝ) (1/4))
    (by constructor <;> norm_num [y])).1] at ha
  unfold ProfileFaces.F
  rw [e,expand (by norm_num [w])]
  have he := mul_le_mul_of_nonneg_left hg (by norm_num [x,y] : 0 ≤ 1-x+y)
  have ht : (1-x+y)*g ≤ 2*root w-2*w := by
    have h := wlo
    unfold x y g
    unfold w at *
    linarith only [h]
  have helper (A B C r t : ℝ) (h1 : 1/2-B ≤ A) (h2 : B ≤ C) (h3 : C ≤ 2*r-2*t) :
      0 ≤ A+(2*r-2*t-1/2) := by linarith
  exact helper _ _ _ _ _ ha he ht

#print axioms ulo
#print axioms uhi
#print axioms wlo
#print axioms whi
#print axioms ledge
#print axioms hedge
#print axioms expand
#print axioms lower
#print axioms upper
end
end Periodic.ProfileStart
