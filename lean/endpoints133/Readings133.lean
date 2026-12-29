import Intervals131
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Range
open Filter131.Intervals
namespace Filter133.Readings
set_option maxRecDepth 24000
set_option maxHeartbeats 0

-- The pair at index zero encloses 10^6 X_229.
def table : List (ℤ × ℤ) := [
  (-8609404, -4305237),
  (16881952, 18724154),
  (27550014, 28335034),
  (31842421, 32175485),
  (33409388, 33550087),
  (33820895, 33880075),
  (33748997, 33773783),
  (33479935, 33490272),
  (33134921, 33139216),
  (32764909, 32766686),
  (32391074, 32391808),
  (32022040, 32022342),
  (31661164, 31661289),
  (31309614, 31309667),
  (30967654, 30967677),
  (30635187, 30635198),
  (30311970, 30311977),
  (29997717, 29997721),
  (29692125, 29692128),
  (29394897, 29394900),
  (29105746, 29105749),
  (28824393, 28824396),
  (28550573, 28550576),
  (28284032, 28284035),
  (28024525, 28024528),
  (27771818, 27771821),
  (27525687, 27525690),
  (27285919, 27285922),
  (27052306, 27052309),
  (26824651, 26824654),
  (26602765, 26602768),
  (26386467, 26386470),
  (26175580, 26175583),
  (25969939, 25969942),
  (25769381, 25769384),
  (25573753, 25573756),
  (25382903, 25382906),
  (25196691, 25196694),
  (25014978, 25014981),
  (24837631, 24837634),
  (24664523, 24664526),
  (24495531, 24495534),
  (24330536, 24330539),
  (24169426, 24169429),
  (24012089, 24012092),
  (23858420, 23858423),
  (23708316, 23708319),
  (23561680, 23561683),
  (23418416, 23418419),
  (23278433, 23278436),
  (23141642, 23141645),
  (23007957, 23007960),
  (22877296, 22877299),
  (22749580, 22749583),
  (22624731, 22624734),
  (22502675, 22502678),
  (22383339, 22383342),
  (22266655, 22266658),
  (22152554, 22152557),
  (22040973, 22040976),
  (21931847, 21931850),
  (21825116, 21825119),
  (21720720, 21720723),
  (21618604, 21618607),
  (21518710, 21518713),
  (21420987, 21420990),
  (21325381, 21325384),
  (21231842, 21231845),
  (21140322, 21140325),
  (21050773, 21050776),
  (20963149, 20963152),
  (20877407, 20877410),
  (20793502, 20793505),
  (20711393, 20711396),
  (20631038, 20631041),
  (20552400, 20552403),
  (20475439, 20475442),
  (20400119, 20400122),
  (20326403, 20326406),
  (20254256, 20254259),
  (20183644, 20183647),
  (20114534, 20114537),
  (20046893, 20046896),
  (19980691, 19980694),
  (19915897, 19915900),
  (19852483, 19852486),
  (19790417, 19790420),
  (19729674, 19729677),
  (19670224, 19670227),
  (19612044, 19612047),
  (19555105, 19555108),
  (19499385, 19499388),
  (19444855, 19444861),
  (19391080, 19391919),
  (17013139, 21665578)]
def lo (j : ℕ) : ℤ := (table[j-229]?.getD (0,0)).1
def hi (j : ℕ) : ℤ := (table[j-229]?.getD (0,0)).2
def band : Finset ℕ := (Finset.range 70).image (fun j => j+252)

def headBand : Finset ℕ := (Finset.range 94).image (fun j => j+230)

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

theorem interval_member {k : ℕ} (hk : 230 ≤ k) (hu : k ≤ 323) : k ∈ headBand := by
  apply Finset.mem_image.mpr
  exact ⟨k-230, Finset.mem_range.mpr (by omega), by omega⟩

def positiveFrom (X : ℕ → ℝ) (n : ℕ) : Prop := ∀ k, n ≤ k → 0 < X k

theorem onset (X : ℕ → ℝ) (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k)
    {n : ℕ} (h : positiveFrom X n) (hmin : ∀ m, positiveFrom X m → n ≤ m) :
    n = 230 ∨ 325 ≤ n := by
  have he := certified_head X hh hl
  have hn : 229 < n := lt_of_not_ge fun h' => (not_lt_of_ge he.1.le) (h 229 h')
  by_cases hb : 325 ≤ n
  · exact Or.inr hb
  left
  have hall : positiveFrom X 230 := by
    intro k hk
    by_cases h' : k ≤ 323
    · exact he.2 k (interval_member hk h')
    · exact h k (by omega)
  exact le_antisymm (hmin 230 hall) (by omega)

theorem entry : ∀ k ∈ band, 252 ≤ k ∧ k ≤ 321 ∧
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
    40000*(weight (k : ℤ)*1000001) < 100000*margin (k : ℤ) (lo (k+1)) (hi (k-1)) 1000001 := by
  decide +kernel

theorem lower_gap (X c : ℕ → ℝ) {k : ℕ} (h : k ∈ band) (hc : 0 < c k)
    (hlo : (lo (k+1) : ℝ) ≤ 1000000 * X (k+1))
    (hhi : 1000000 * X (k-1) ≤ (hi (k-1) : ℝ))
    (hC : 1000000 * c k ≤ 1000001) :
    40000/100000 < gap k (X (k+1)) (X (k-1)) (c k) := by
  have hk : 252 ≤ (k : ℤ) := by exact_mod_cast (entry k h).1
  have hb := gap_gt_int (S:=1000000) (P:=40000) (Q:=100000) (x:=X (k+1)) (y:=X (k-1))
    hk hc (by decide) (by simpa using hlo) (by simpa using hhi) (by simpa using hC)
    (by decide) (by decide) (lower_table k h)
  simpa using hb

theorem last_endpoints : 15000000 < lo 323 ∧ hi 321 < 21500000 := by decide +kernel

theorem last_reset (x y c : ℝ) (h₁ : (lo 323 : ℝ) ≤ 1000000*x)
    (h₂ : 1000000*y ≤ (hi 321 : ℝ)) (hc : 1 ≤ c) (hc' : 1000000*c ≤ 1000001) :
    6 < centered 322 x c ∧ centered 320 y c < 10 ∧
    1 < centered 322 x c - 1/2 * centered 320 y c := by
  have he : (15000000 : ℝ) < (lo 323 : ℝ) := by exact_mod_cast last_endpoints.1
  have hf : (hi 321 : ℝ) < (21500000 : ℝ) := by exact_mod_cast last_endpoints.2
  have hp : 0 < c := by linarith
  have a : 6 < centered 322 x c := by
    unfold centered
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by norm_num; positivity)]
    linarith
  have b : centered 320 y c < 10 := by
    unfold centered
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num; positivity)]
    linarith
  exact ⟨a, b, by linarith⟩

#print axioms last_endpoints
#print axioms last_reset

#print axioms lower_table
#print axioms lower_gap
#print axioms interval_member
#print axioms onset
#print axioms signs
#print axioms certified_head
#print axioms entry
#print axioms exact_debit
end Filter133.Readings
