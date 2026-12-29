import Score134
import Readings133

open Filter131.Intervals Filter133.Readings Filter134.Score
namespace Filter134.Bands
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 0

-- Separate input. The gap test uses both endpoints at scale 10^8.
def endpoints : List (ℤ × ℤ) := [
  (2433053780, 2433053781),
  (2416942721, 2416942722),
  (2401209004, 2401209005),
  (2385842112, 2385842113),
  (2370831760, 2370831761),
  (2356168171, 2356168172),
  (2341841768, 2341841769),
  (2327843458, 2327843459),
  (2314164312, 2314164313),
  (2300795860, 2300795861),
  (2287729773, 2287729774),
  (2274958153, 2274958154),
  (2262473221, 2262473222),
  (2250267606, 2250267607),
  (2238334035, 2238334036),
  (2226665625, 2226665626),
  (2215255566, 2215255567),
  (2204097426, 2204097427),
  (2193184825, 2193184826),
  (2182511744, 2182511745),
  (2172072199, 2172072200),
  (2161860556, 2161860557),
  (2151871198, 2151871199),
  (2142098845, 2142098846),
  (2132538218, 2132538219),
  (2123184367, 2123184368),
  (2114032328, 2114032329),
  (2105077455, 2105077456),
  (2096315075, 2096315076),
  (2087740825, 2087740826),
  (2079350303, 2079350304),
  (2071139408, 2071139409),
  (2063103989, 2063103990),
  (2055240190, 2055240191),
  (2047544094, 2047544095),
  (2040012072, 2040012073),
  (2032640424, 2032640425),
  (2025425734, 2025425735),
  (2018364503, 2018364504),
  (2011453513, 2011453514),
  (2004689455, 2004689456),
  (1998069293, 1998069294),
  (1991589896, 1991589897),
  (1985248400, 1985248401),
  (1979041838, 1979041839),
  (1972967507, 1972967508),
  (1967022592, 1967022593),
  (1961204544, 1961204545),
  (1955510689, 1955510690),
  (1949938619, 1949938620),
  (1944485796, 1944485797),
  (1939149943, 1939149944),
  (1933928648, 1933928649),
  (1928819758, 1928819759),
  (1923820979, 1923820980),
  (1918930274, 1918930275),
  (1914145459, 1914145460),
  (1909464607, 1909464608),
  (1904885637, 1904885638),
  (1900406726, 1900406727),
  (1896025890, 1896025891),
  (1891741401, 1891741402),
  (1887551368, 1887551369),
  (1883454153, 1883454154),
  (1879447951, 1879447952),
  (1875531210, 1875531211),
  (1871702206, 1871702207),
  (1867959468, 1867959469),
  (1864301347, 1864301348),
  (1860726448, 1860726449),
  (1857233195, 1857233196),
  (1853820264, 1853820265),
  (1850486145, 1850486146),
  (1847229584, 1847229585),
  (1844049135, 1844049136),
  (1840943606, 1840943607),
  (1837911612, 1837911613),
  (1834952022, 1834952023),
  (1832063507, 1832063508),
  (1829244993, 1829244994),
  (1826495205, 1826495206),
  (1823813123, 1823813124),
  (1821197523, 1821197524),
  (1818647437, 1818647438),
  (1816161687, 1816161688),
  (1813739355, 1813739356),
  (1811379307, 1811379308),
  (1809080671, 1809080672),
  (1806842357, 1806842358),
  (1804663538, 1804663539),
  (1802543162, 1802543163),
  (1800480443, 1800480444),
  (1798474369, 1798474370),
  (1796524194, 1796524195),
  (1794628942, 1794628943),
  (1792787903, 1792787904),
  (1791000135, 1791000136),
  (1789264966, 1789264967),
  (1787581352, 1787581622),
  (1785127055, 1786771036)]
def l (n : ℕ) : ℤ := (endpoints[n-271]?.getD (0,0)).1
def u (n : ℕ) : ℤ := (endpoints[n-271]?.getD (0,0)).2
def active : Finset ℕ := (Finset.range 98).image (fun i => i+272)
def charge (k n d a b : Nat) : Prop :=
  b * 9 * 21000 * 145 * (197392089*4096*21000)^k * 4200 * 1155000^(2*n) * 2006 <
    a * (10000000*2450)^k * Filter134.Dots.fac (k-1) * 4503063779 *
    (d*d*21000)^n * 1000
theorem terminal :
    21000 < 145^2 ∧ 2000 * 1000000 < 2006 * (1000000-2161) ∧
    charge 369 1176 30760 235 (10^11) ∧ charge 543 2001 24620 61 (10^37) := by
  unfold charge
  decide +kernel

theorem check : ∀ k ∈ active,
    288485*(weight (k : ℤ)*100000100) <
    1000000*margin (k : ℤ) (l (k+1)) (u (k-1)) 100000100 := by
  decide +kernel

theorem original {k : ℕ} {x y c : ℝ} (hk : 272 ≤ k) (ht : k ≤ 369)
    (hc : 0 < c) (hl : (l (k+1) : ℝ) ≤ 100000000*x)
    (hu : 100000000*y ≤ (u (k-1) : ℝ)) (hb : 100000000*c ≤ 100000100) :
    288485/1000000 < gap k x y c := by
  have mem : k ∈ active := Finset.mem_image.mpr
    ⟨k-272, Finset.mem_range.mpr (by omega), by omega⟩
  have hm := gap_gt_int (k:=(k:ℤ)) (S:=100000000) (P:=288485) (Q:=1000000) (x:=x) (y:=y)
    (by omega) hc (by decide) (by simpa using hl) (by simpa using hu) (by simpa using hb)
    (by decide) (by decide) (check k mem)
  simpa using hm

theorem response {k : ℕ} {x y c v : ℝ} (hk : 272 ≤ k) (ht : k ≤ 369)
    (hc : 0 < c) (hl : (l (k+1) : ℝ) ≤ 100000000*x)
    (hu : 100000000*y ≤ (u (k-1) : ℝ)) (hb : 100000000*c ≤ 100000100)
    (he : gap k x y c - 235/100000000000 ≤ v) :
    (288485-1:ℝ)/1000000 < v := by
  linarith only [original hk ht hc hl hu hb,he]

-- The following two theorems do not use the table above.
def identified (X G : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 270 ≤ k → k ≤ 369 →
    226*227*X (k+1) = ((k:ℝ)-1)*(k-2:ℝ)*G k ∧
    (numerator k : ℝ) ≤ (G k+11/1000) * (denominator k : ℝ)

theorem head (X G : ℕ → ℝ)
    (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k)
    (hx : identified X G) :
    X 229 < 0 ∧ ∀ n, 230 ≤ n → n ≤ 370 → 0 < X n := by
  obtain ⟨hneg,hpos⟩ := certified_head X hh hl
  refine ⟨hneg,?_⟩
  intro n hn hu
  by_cases he : n ≤ 323
  · exact hpos n (interval_member hn he)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hk : 270 ≤ k := by omega
  have ht : k ≤ 369 := by omega
  obtain ⟨hid,hscore⟩ := hx k hk ht
  have hp : 0 < G k := (reserve k hk ht (G k) 0 (by norm_num) hscore).1
  have h : (270:ℝ) ≤ k := by exact_mod_cast hk
  have ht' := mul_pos (mul_pos (show 0 < (k:ℝ)-1 by linarith)
    (show 0 < (k:ℝ)-2 by linarith)) hp
  rw [← hid] at ht'
  exact pos_of_mul_pos_right ht' (by norm_num)

theorem earliest (X G : ℕ → ℝ)
    (hh : 1000000 * X 229 ≤ (hi 229 : ℝ))
    (hl : ∀ k ∈ headBand, (lo k : ℝ) ≤ 1000000 * X k)
    (hx : identified X G) {n : ℕ} (h : positiveFrom X n)
    (hmin : ∀ m, positiveFrom X m → n ≤ m) :
    n = 230 ∨ 372 ≤ n := by
  have hp := head X G hh hl hx
  have hn : 229 < n := lt_of_not_ge fun h' => (not_lt_of_ge hp.1.le) (h 229 h')
  by_cases hb : 372 ≤ n
  · exact Or.inr hb
  left
  have hall : positiveFrom X 230 := by
    intro m hm
    by_cases h' : m ≤ 370
    · exact hp.2 m hm h'
    · exact h m (by omega)
  exact le_antisymm (hmin 230 hall) (by omega)

#print axioms terminal
#print axioms check
#print axioms response
#print axioms original
#print axioms head
#print axioms earliest
end
end Filter134.Bands
