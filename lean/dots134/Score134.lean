import Dots134
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter134.Score
open Filter134.Dots
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def numerator (k : Nat) : Int := signedSum k * 197392088^k
def denominator (k : Nat) : Int := 489 * (2^11200) * 59^k * 4503063781 * (fac (k-1) : Int)

theorem all_checks (k : Nat) (lo : 270 ≤ k) (hi : k ≤ 369) : passes k := by
  interval_cases k
  · exact slot270
  · exact slot271
  · exact slot272
  · exact slot273
  · exact slot274
  · exact slot275
  · exact slot276
  · exact slot277
  · exact slot278
  · exact slot279
  · exact slot280
  · exact slot281
  · exact slot282
  · exact slot283
  · exact slot284
  · exact slot285
  · exact slot286
  · exact slot287
  · exact slot288
  · exact slot289
  · exact slot290
  · exact slot291
  · exact slot292
  · exact slot293
  · exact slot294
  · exact slot295
  · exact slot296
  · exact slot297
  · exact slot298
  · exact slot299
  · exact slot300
  · exact slot301
  · exact slot302
  · exact slot303
  · exact slot304
  · exact slot305
  · exact slot306
  · exact slot307
  · exact slot308
  · exact slot309
  · exact slot310
  · exact slot311
  · exact slot312
  · exact slot313
  · exact slot314
  · exact slot315
  · exact slot316
  · exact slot317
  · exact slot318
  · exact slot319
  · exact slot320
  · exact slot321
  · exact slot322
  · exact slot323
  · exact slot324
  · exact slot325
  · exact slot326
  · exact slot327
  · exact slot328
  · exact slot329
  · exact slot330
  · exact slot331
  · exact slot332
  · exact slot333
  · exact slot334
  · exact slot335
  · exact slot336
  · exact slot337
  · exact slot338
  · exact slot339
  · exact slot340
  · exact slot341
  · exact slot342
  · exact slot343
  · exact slot344
  · exact slot345
  · exact slot346
  · exact slot347
  · exact slot348
  · exact slot349
  · exact slot350
  · exact slot351
  · exact slot352
  · exact slot353
  · exact slot354
  · exact slot355
  · exact slot356
  · exact slot357
  · exact slot358
  · exact slot359
  · exact slot360
  · exact slot361
  · exact slot362
  · exact slot363
  · exact slot364
  · exact slot365
  · exact slot366
  · exact slot367
  · exact slot368
  · exact slot369

theorem positive (k : Nat) : 0 < fac k := by
  induction k with
  | zero => decide
  | succ k h => rw [fac]; exact Nat.mul_pos h (Nat.succ_pos _)

theorem lower (k : Nat) (lo : 270 ≤ k) (hi : k ≤ 369) :
    (678 : ℤ) * denominator k ≤ 100 * numerator k := by
  have t := all_checks k lo hi
  unfold passes at t
  unfold numerator denominator
  simpa only [mul_assoc] using t

theorem reserve (k : Nat) (lo : 270 ≤ k) (hi : k ≤ 369) (g c : ℝ)
    (hc : c ≤ 1000001/1000000)
    (herr : (numerator k : ℝ) ≤ (g+11/1000) * (denominator k : ℝ)) :
    c < g ∧ 678/100 - (11:ℝ)/1000 ≤ g := by
  have H : (678 : ℝ) * (denominator k : ℝ) ≤ 100 * (numerator k : ℝ) := by
    exact_mod_cast lower k lo hi
  have h : 0 < denominator k := by
    unfold denominator
    have hp := positive (k-1)
    positivity
  have hd : (0:ℝ) < denominator k := by exact_mod_cast h
  have hG : (678:ℝ)/100 - 11/1000 ≤ g := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [H,herr]
  exact ⟨by linarith,hG⟩

#print axioms all_checks
#print axioms positive
#print axioms lower
#print axioms reserve
end Filter134.Score
