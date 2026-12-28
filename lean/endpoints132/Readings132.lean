import Intervals131
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
open Filter131.Intervals
namespace Filter132.Readings
set_option maxRecDepth 24000
set_option maxHeartbeats 0

-- The pair at index zero encloses 10^6 X_229.
def table : List (ℤ × ℤ) := [
  (-8609403, -4305238),
  (16881953, 18724153),
  (27550015, 28335033),
  (31842422, 32175484),
  (33409389, 33550086),
  (33820896, 33880074),
  (33748998, 33773782),
  (33479936, 33490271),
  (33134922, 33139215),
  (32764910, 32766685),
  (32391075, 32391807),
  (32022041, 32022341),
  (31661165, 31661288),
  (31309615, 31309666),
  (30967655, 30967676),
  (30635188, 30635197),
  (30311971, 30311976),
  (29997718, 29997720),
  (29692126, 29692127),
  (29394898, 29394899),
  (29105747, 29105748),
  (28824394, 28824395),
  (28550574, 28550575),
  (28284033, 28284034),
  (28024526, 28024527),
  (27771819, 27771820),
  (27525688, 27525689),
  (27285920, 27285921),
  (27052307, 27052308),
  (26824652, 26824653),
  (26602766, 26602767),
  (26386468, 26386469),
  (26175581, 26175582),
  (25969940, 25969941),
  (25769382, 25769383),
  (25573754, 25573755),
  (25382904, 25382905),
  (25196692, 25196693),
  (25014979, 25014980),
  (24837632, 24837633),
  (24664524, 24664525),
  (24495532, 24495533),
  (24330537, 24330538),
  (24169427, 24169428),
  (24012090, 24012091),
  (23858421, 23858422),
  (23708317, 23708318),
  (23561681, 23561682),
  (23418417, 23418418),
  (23278434, 23278435),
  (23141643, 23141644),
  (23007958, 23007959),
  (22877297, 22877298),
  (22749581, 22749582),
  (22624732, 22624733),
  (22502676, 22502677),
  (22383340, 22383341),
  (22266656, 22266657),
  (22152555, 22152556),
  (22040974, 22040975),
  (21931848, 21931849),
  (21825117, 21825118),
  (21720721, 21720722),
  (21618605, 21618606),
  (21518711, 21518712),
  (21420988, 21420989),
  (21325382, 21325383),
  (21231843, 21231844),
  (21140323, 21140324),
  (21050774, 21050775),
  (20963150, 20963151),
  (20877408, 20877409),
  (20793503, 20793504),
  (20711394, 20711395),
  (20631039, 20631040),
  (20552401, 20552402),
  (20475440, 20475441),
  (20400120, 20400121),
  (20326385, 20326423),
  (20066005, 20442489)]
def lo (j : ℕ) : ℤ := (table[j-229]?.getD (0,0)).1
def hi (j : ℕ) : ℤ := (table[j-229]?.getD (0,0)).2
def band : Finset ℕ := (Finset.range 56).image (fun j => j+252)

def headBand : Finset ℕ := (Finset.range 79).image (fun j => j+230)

theorem signs : hi 229 < 0 ∧ ∀ k ∈ headBand, 0 < lo k := by decide +kernel

theorem certified_head (X : ℕ → ℝ) (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k) :
    X 229 < 0 ∧ ∀ k ∈ headBand, 0 < X k := by
  constructor
  · have he : (hi 229 : ℝ) < 0 := by exact_mod_cast signs.1
    linarith
  · intro k hk
    have he : 0 < (lo k : ℝ) := by exact_mod_cast signs.2 k hk
    linarith [hl k hk]

theorem interval_member {k : ℕ} (hk : 230 ≤ k) (hu : k ≤ 308) : k ∈ headBand := by
  apply Finset.mem_image.mpr
  exact ⟨k-230, Finset.mem_range.mpr (by omega), by omega⟩

def positiveFrom (X : ℕ → ℝ) (n : ℕ) : Prop := ∀ k, n ≤ k → 0 < X k

theorem onset (X : ℕ → ℝ) (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k)
    {n : ℕ} (h : positiveFrom X n) (hmin : ∀ m, positiveFrom X m → n ≤ m) :
    n = 230 ∨ 310 ≤ n := by
  have he := certified_head X hh hl
  have hn : 229 < n := lt_of_not_ge fun h' => (not_lt_of_ge he.1.le) (h 229 h')
  by_cases hb : 310 ≤ n
  · exact Or.inr hb
  left
  have hall : positiveFrom X 230 := by
    intro k hk
    by_cases h' : k ≤ 308
    · exact he.2 k (interval_member hk h')
    · exact h k (by omega)
  exact le_antisymm (hmin 230 hall) (by omega)

theorem entry : ∀ k ∈ band, 252 ≤ k ∧ k ≤ 307 ∧
    0 < margin (k : ℤ) (lo (k+1)) (hi (k-1)) 1000001 := by
  decide +kernel

theorem exact_debit (X c : ℕ → ℝ)
    (hc : ∀ k ∈ band, 0 < c k)
    (hp : ∀ k ∈ band, c (k-2) = c k)
    (hlo : ∀ k ∈ band, (lo (k+1) : ℝ) ≤ 1000000 * X (k+1))
    (hhi : ∀ k ∈ band, 1000000 * X (k-1) ≤ (hi (k-1) : ℝ))
    (hC : ∀ k ∈ band, 1000000 * c k ≤ 1000001) :
    (∑ k ∈ band, (max 0 (-(z X c k - ratio k * z X c (k-2))))^2 / (1-(ratio k)^2)) = 0 := by
  have hk : ∀ k ∈ band, 252 ≤ k := fun k h => (entry k h).1
  rw [seq_sum band X c hk hp]
  apply free_sum band X c lo hi (fun _ => 1000001) (S:=1000000) (by decide) hk hc
  · simpa using hlo
  · simpa using hhi
  · simpa using hC
  · exact fun k h => (entry k h).2.2

theorem lower_table : ∀ k ∈ band,
    47027*(weight (k : ℤ)*1000001) < 100000*margin (k : ℤ) (lo (k+1)) (hi (k-1)) 1000001 := by
  decide +kernel

theorem lower_gap (X c : ℕ → ℝ) {k : ℕ} (h : k ∈ band) (hc : 0 < c k)
    (hlo : (lo (k+1) : ℝ) ≤ 1000000 * X (k+1))
    (hhi : 1000000 * X (k-1) ≤ (hi (k-1) : ℝ))
    (hC : 1000000 * c k ≤ 1000001) :
    47027/100000 < gap k (X (k+1)) (X (k-1)) (c k) := by
  have hk : 252 ≤ (k : ℤ) := by exact_mod_cast (entry k h).1
  have hb := gap_gt_int (S:=1000000) (P:=47027) (Q:=100000) (x:=X (k+1)) (y:=X (k-1))
    hk hc (by decide) (by simpa using hlo) (by simpa using hhi) (by simpa using hC)
    (by decide) (by decide) (lower_table k h)
  simpa using hb

#print axioms lower_table
#print axioms lower_gap
#print axioms interval_member
#print axioms onset
#print axioms signs
#print axioms certified_head
#print axioms entry
#print axioms exact_debit
end Filter132.Readings
