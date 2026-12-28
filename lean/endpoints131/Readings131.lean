import Intervals131
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
open Filter131.Intervals
namespace Filter131.Readings
set_option maxRecDepth 24000
set_option maxHeartbeats 0

-- The pair at index zero encloses 10^6 X_251.
def table : List (ℤ × ℤ) := [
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
  (23418411, 23418425),
  (23203890, 23352979)]
def lo (j : ℕ) : ℤ := (table[j-251]?.getD (0,0)).1
def hi (j : ℕ) : ℤ := (table[j-251]?.getD (0,0)).2
def band : Finset ℕ := (Finset.range 26).image (fun j => j+252)

theorem entry : ∀ k ∈ band, 252 ≤ k ∧ k ≤ 277 ∧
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

#print axioms entry
#print axioms exact_debit
end Filter131.Readings
