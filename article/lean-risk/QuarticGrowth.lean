import QuarticSitesScale
namespace Periodic.QuarticGrowth
open QuarticSitesScale
noncomputable section
set_option maxHeartbeats 1300000
variable {n : ℕ} {x y z a b : ℝ}

theorem increment (n p : ℕ) :
    c n^(p+1) + (c (n+1))^p/2 ≤ c (n+1)^(p+1) := by
  have h : c n ≤ c (n+1) := by rw [next]; linarith
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (positive n).le h p) (positive n).le
  rw [pow_succ,pow_succ]
  linarith only [hh,congrArg (fun u : ℝ => c (n+1)^p*u) (next n)]

theorem cost (hb : 0 ≤ b) (hx : |x| ≤ b) (hy : |y| ≤ 2*b^3)
    (hz : |z| ≤ 12*b^5) : |4*x*z+3*y^2| ≤ 60*b^6 := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_pos (by norm_num : (0:ℝ)<3)]
  have h := mul_le_mul hx hz (abs_nonneg _) hb
  have h' := pow_le_pow_left₀ (abs_nonneg y) hy 2
  linarith only [h,h']

theorem first (ha : |a| ≤ c n) (hh : |b| ≤ |a|+1/2) :
    |b| ≤ c (n+1) := by
  rw [next]
  linarith

theorem second (ha : |a| ≤ 2*c n^3) (hx : |x| ≤ c (n+1))
    (hh : |b| ≤ |a|+x^2) : |b| ≤ 2*c (n+1)^3 := by
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  linarith only [ha,hh,h,increment n 2]

theorem third (ha : |a| ≤ 12*c n^5) (hx : |x| ≤ c (n+1))
    (hy : |y| ≤ 2*c (n+1)^3)
    (hh : |b| ≤ |a|+ |3*x*y|) : |b| ≤ 12*c (n+1)^5 := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at hh
  have h := mul_le_mul hx hy (abs_nonneg _) (positive _).le
  linarith only [ha,hh,h,increment n 4]

theorem fourth (ha : |a| ≤ 120*c n^7) (hx : |x| ≤ c (n+1))
    (hy : |y| ≤ 2*c (n+1)^3) (hz : |z| ≤ 12*c (n+1)^5)
    (hh : |b| ≤ |a|+ |4*x*z+3*y^2|) : |b| ≤ 120*c (n+1)^7 := by
  linarith only [ha,hh,cost (positive _).le hx hy hz,increment n 6]

theorem endpoint (ha : |a| ≤ 120*c 0^7) (hx : |x| ≤ c 0)
    (hy : |y| ≤ 2*c 0^3) (hz : |z| ≤ 12*c 0^5)
    (hh : 9/5* |b| ≤ |a|+ |4*x*z+3*y^2|) : |b| ≤ 120*c 0^7 := by
  have h := cost (positive _).le hx hy hz
  unfold c at ha h ⊢
  norm_num at ha h ⊢
  linarith only [ha,hh,h]

#print axioms increment
#print axioms cost
#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms endpoint
end
end Periodic.QuarticGrowth

