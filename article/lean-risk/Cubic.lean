import Frame

namespace Periodic.Cubic
noncomputable section
open Grid Physical
set_option maxHeartbeats 1800000

def affine (c b t : ℝ) := c + 6*b*t

theorem aff_cont (c b : ℝ) : Continuous (affine c b) :=
  continuous_const.add (continuous_const.mul continuous_id')

theorem primitive_one (c b : ℝ) :
    primitive (affine c b) = fun t => c*t + 3*b*t^2 := by
  let F (t : ℝ) := c*t + 3*b*t^2
  have h (t : ℝ) : HasDerivAt F (affine c b t) t := by
    convert ((hasDerivAt_id' t).const_mul c).add
      (((hasDerivAt_id' t).pow 2).const_mul (3*b)) using 1
    simp [affine]
    ring
  ext t
  rw [primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      ((aff_cont c b).intervalIntegrable _ _)]
  simp [F]

theorem primitive_two (c b : ℝ) :
    primitive (primitive (affine c b)) = fun t => c/2*t^2 + b*t^3 := by
  let F (t : ℝ) := c/2*t^2 + b*t^3
  have h (t : ℝ) : HasDerivAt F (primitive (affine c b) t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul (c/2)).add
      (((hasDerivAt_id' t).pow 3).const_mul b) using 1
    simp [primitive_one]
    ring
  ext t
  rw [primitive,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      ((primitive_cont (aff_cont c b)).intervalIntegrable _ _)]
  simp [F]

theorem form (c b u v t : ℝ) :
    kernel (affine c b) u v t = c/2*t^2 + b*t^3 + u + (v-u-(c/2+b))*t := by
  rw [kernel,primitive_two]; simp

theorem masses (c b : ℝ) : L (affine c b) = c/2+b ∧ R (affine c b) = c/2+2*b := by
  have he := slopes (aff_cont c b) 0 0
  rw [derivative (aff_cont c b),primitive_two,primitive_one] at he
  simp only [one_pow,zero_pow (by decide : 2 ≠ 0)] at he
  constructor <;> linarith [he.1,he.2]

def a (δ : ℝ) := 3/4-δ+δ^2/2
def h (δ : ℝ) := 1-a δ
def depth (δ : ℝ) := a δ ^ 2 - 1/2
def C (δ : ℝ) := (1-h δ ^ 2)/2
def b (δ : ℝ) := (C δ-δ/2)/(δ*(1+δ))
def p (δ : ℝ) : Cells := fun i =>
  if i = 0 then affine (1+6*b δ) (-b δ)
  else if i = 3 then affine 1 (b δ)
  else affine 1 0
def x (δ : ℝ) : Path := fun i => if i = 1 ∨ i = 3 then C δ else
  if i = 2 then -(h δ)^2/2 else 0
def z (δ : ℝ) : Path := fun i => if i = 2 then -depth δ else 0
def valid (δ : ℝ) := δ ∈ Set.Ioo (0:ℝ) (1/32)
variable {δ : ℝ}

theorem bounds (hd : valid δ) : 23/32 < a δ ∧ a δ < 3/4 ∧ 1/4 < h δ ∧ h δ < 9/32 := by
  have ht : 23/32 < a δ := by unfold a; linarith [hd.2,sq_nonneg δ]
  have hu : a δ < 3/4 := by unfold a; nlinarith [hd.1,hd.2]
  exact ⟨ht,hu,by unfold h;linarith,by unfold h;linarith⟩

theorem depth_bounds (hd : valid δ) :
    0 < depth δ ∧ 1/16-2*δ < depth δ ∧ depth δ < 1/16 := by
  obtain ⟨ht,hu,_,_⟩ := bounds hd
  have hl : 3/4-δ < a δ := by unfold a; nlinarith [hd.1]
  unfold depth
  exact ⟨by nlinarith,by nlinarith [hd.1,hd.2],by nlinarith⟩

theorem parameters (hd : valid δ) : 1/4 < C δ ∧ C δ < 1/2 ∧ 0 < b δ ∧
    C δ = δ*(1/2 + b δ*(1+δ)) := by
  obtain ⟨_,_,ht,hu⟩ := bounds hd
  have hC : 1/4 < C δ := by unfold C; nlinarith
  have pos := hd.1
  refine ⟨hC,by unfold C; nlinarith,div_pos (by linarith [hd.2]) (by positivity),?_⟩
  unfold b
  field_simp
  ring

theorem cont (δ : ℝ) (i : ℕ) : Continuous (p δ i) := by
  unfold p
  split_ifs <;> exact aff_cont _ _

theorem positive (hd : valid δ) (i : ℕ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 < p δ i t := by
  have hb := (parameters hd).2.2.1
  unfold p affine
  split_ifs <;> nlinarith [ht.1,ht.2]

theorem joins (δ : ℝ) (i : ℕ) (hi : i < 3) : p δ i 1 = p δ (i+1) 0 := by
  interval_cases i <;> norm_num [p,affine]

def outer (δ t : ℝ) := t*(t-(1-δ))*(1/2+b δ*(1+δ)+b δ*(1-t))
def middle (δ t : ℝ) := ((1-t)^2-h δ^2)/2
def K (δ : ℝ) (i : ℕ) := kernel (p δ i) (x δ i) (x δ (i+1))

theorem pieces (hd : valid δ) (t : ℝ) :
    K δ 0 t = outer δ t ∧ K δ 1 t = middle δ t ∧
    K δ 2 t = middle δ (1-t) ∧ K δ 3 t = outer δ (1-t) := by
  have E := (parameters hd).2.2.2
  constructor
  · norm_num [K,x,p,form,outer]
    rw [E]; ring
  constructor
  · norm_num [K,x,p,form,middle,C]; ring
  constructor
  · norm_num [K,x,p,form,middle,C]; ring
  · norm_num [K,x,p,form,outer]
    rw [E]; ring

#print axioms aff_cont
#print axioms primitive_one
#print axioms primitive_two
#print axioms form
#print axioms masses
#print axioms bounds
#print axioms depth_bounds
#print axioms parameters
#print axioms cont
#print axioms positive
#print axioms joins
#print axioms pieces
end
end Periodic.Cubic
