import QuarticChain
import QuarticTaylor
namespace Periodic.QuarticScaling
open QuarticChain QuarticMass QuarticRows QuarticTaylor
noncomputable section
set_option maxHeartbeats 1500000
variable {u : ℝ}

theorem first (hu : 0 < u) : chain (space u 3) (jet u) 1 = bound1*weight u := by
  norm_num [chain,space,jet,bound1,weight]
  field_simp

theorem second (hu : 0 < u) : chain (space u 2) (jet u) 2 = bound2*weight u := by
  norm_num [chain,space,jet,bound2,weight]
  field_simp

theorem third (hu : 0 < u) : chain (space u 1) (jet u) 3 = bound3*weight u := by
  norm_num [chain,space,jet,bound3,weight]
  field_simp

theorem fourth (hu : 0 < u) : chain (space u 0) (jet u) 4 = bound4*weight u := by
  norm_num [chain,space,jet,bound4,weight]
  field_simp

def coeff (V : ℕ → ℕ → ℝ) (X : ℕ → ℝ) : ℕ → ℝ
  | 0 => chain (V 0) X 0
  | 1 => chain (V 1) X 0 + chain (V 0) X 1
  | 2 => chain (V 2) X 0 + chain (V 1) X 1 + chain (V 0) X 2/2
  | 3 => chain (V 3) X 0 + chain (V 2) X 1 + chain (V 1) X 2/2 + chain (V 0) X 3/6
  | _ => 0

theorem one (hu : 0 < u) : coeff (space u) (jet u) 1 = R1*u^8*ratio u := by
  norm_num [coeff,chain,space,jet,R1]
  field_simp

theorem two (hu : 0 < u) : coeff (space u) (jet u) 2 = R2*u^6*ratio u := by
  norm_num [coeff,chain,space,jet,R2]
  field_simp

theorem three (hu : 0 < u) : coeff (space u) (jet u) 3 = R3*u^4*ratio u := by
  norm_num [coeff,chain,space,jet,R3]
  field_simp

#print axioms first
#print axioms second
#print axioms third
#print axioms fourth
#print axioms one
#print axioms two
#print axioms three
end
end Periodic.QuarticScaling

