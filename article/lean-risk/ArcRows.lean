import ArcStart

namespace Periodic.ArcRows
noncomputable section
set_option maxHeartbeats 4000000

/-- Row [l,v] uses m and T to bound the first initial length, L to bound
the drop, C to bound the next terminal length and n as a lower bound for
the next initial length. All tests involve rational arithmetic only. -/
def Good (l v m T L C n : ℝ) : Prop :=
  0 ≤ l ∧ v ≤ 0.234 ∧ 0 ≤ m ∧ m ≤ 1 ∧ T ≤ 1 ∧ 0 ≤ n ∧ n ≤ 1 ∧
  0.27 ≤ C ∧ C ≤ 0.312 ∧ L ≤ 0.55 ∧
  m*(1-l) ≤ 0.23621 ∧ (1-T)^2 ≤ 0.40808+l^2 ∧
  T*(1-l)*(3-L*(1+m-v)) ≤ 0.23621*(3+1.256*L) ∧
  (0.312 ≤ C ∨ (0.28 ≤ C ∧ 1-4*L ≥ 0.60*(1-2*L)) ∨ 1-4*L ≥ 0.82*(1-2*L)) ∧
  T^2+2*v-v^2+C^2 ≤ (1-n)^2 ∧
  v*(1-m)*(2+m-v) ≤ 5*n*(1-C) ∧
  v*(1-m)*(3-L*(2+m-v)) < n*(1-C)*(3-5*L)

theorem row0 : Good 0 0.07292 0.236209 0.36119 0.523041 0.312 0.393101 := by
  norm_num [Good]

theorem row1 : Good 0.07292 0.12491 0.254788 0.357042 0.424035 0.312 0.322473 := by
  norm_num [Good]

theorem row2 : Good 0.12491 0.15874 0.269925 0.349093 0.326715 0.312 0.284812 := by
  norm_num [Good]

theorem row3 : Good 0.15874 0.179 0.28078 0.341763 0.250884 0.312 0.26508 := by
  norm_num [Good]

theorem row4 : Good 0.179 0.1905 0.287709 0.336585 0.200674 0.312 0.254785 := by
  norm_num [Good]

theorem row5 : Good 0.1905 0.19684 0.291796 0.33339 0.170569 0.312 0.249381 := by
  norm_num [Good]

theorem row6 : Good 0.19684 0.20027 0.294099 0.331551 0.153475 0.312 0.246538 := by
  norm_num [Good]

theorem row7 : Good 0.20027 0.20211 0.295361 0.330533 0.144079 0.312 0.245037 := by
  norm_num [Good]

theorem row8 : Good 0.20211 0.21358 0.296042 0.32998 0.139655 0.28 0.24579 := by
  norm_num [Good]

theorem row9 : Good 0.21358 0.21989 0.30036 0.326432 0.107149 0.28 0.240797 := by
  norm_num [Good]

theorem row10 : Good 0.21989 0.2233 0.302789 0.324404 0.088763 0.28 0.238175 := by
  norm_num [Good]

theorem row11 : Good 0.2233 0.22513 0.304118 0.323287 0.078684 0.28 0.236788 := by
  norm_num [Good]

theorem row12 : Good 0.22513 0.22943 0.304837 0.322681 0.073339 0.27 0.236294 := by
  norm_num [Good]

theorem row13 : Good 0.22943 0.23175 0.306538 0.321239 0.060388 0.27 0.234566 := by
  norm_num [Good]

theorem row14 : Good 0.23175 0.23299 0.307464 0.320452 0.053337 0.27 0.233653 := by
  norm_num [Good]

theorem row15 : Good 0.23299 0.23365 0.307961 0.320028 0.049546 0.27 0.23317 := by
  norm_num [Good]

theorem row16 : Good 0.23365 0.234 0.308226 0.319801 0.047521 0.27 0.232915 := by
  norm_num [Good]

#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
#print axioms row8
#print axioms row9
#print axioms row10
#print axioms row11
#print axioms row12
#print axioms row13
#print axioms row14
#print axioms row15
#print axioms row16
end
end Periodic.ArcRows
