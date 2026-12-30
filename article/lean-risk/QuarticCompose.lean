import QuarticChain
import QuarticTaylor
namespace Periodic.QuarticCompose
open QuarticMass QuarticRows QuarticChain QuarticTaylor Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000
variable {V X : ℕ → ℝ → ℝ} {k n : ℕ} {x v u : ℝ}

def formula (V X : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) :=
  chain (fun i => V i x) (fun i => X i x) k

theorem derivative (hk : k < 4)
    (hv : ∀ i ≤ k, HasDerivAt (V i) (X 1 x * V (i+1) x) x)
    (hx : ∀ i, 1 ≤ i → i ≤ k → HasDerivAt (X i) (X (i+1) x) x) :
    HasDerivAt (formula V X k) (formula V X (k+1) x) x := by
  interval_cases k
  · exact hv 0 (by decide)
  · have a := hx 1 (by decide) (by decide)
    convert a.mul (hv 1 (by decide)) using 1
    simp only [formula,chain]
    ring
  · have a := hx 1 (by decide) (by decide)
    have b := hx 2 (by decide) (by decide)
    have d := b.mul (hv 1 (by decide))
    have e := (a.pow 2).mul (hv 2 (by decide))
    convert d.add e using 1
    simp only [formula,chain,Pi.pow_apply]
    ring
  · have a := hx 1 (by decide) (by decide)
    have b := hx 2 (by decide) (by decide)
    have c := hx 3 (by decide) (by decide)
    have d := c.mul (hv 1 (by decide))
    have e := ((a.const_mul 3).mul b).mul (hv 2 (by decide))
    have f := (a.pow 3).mul (hv 3 (by decide))
    convert (d.add e).add f using 1
    simp only [formula,chain,Pi.pow_apply,Pi.mul_apply]
    ring

theorem rule {s : Set ℝ} (hs : IsOpen s) (hn : n ≤ 4)
    (hv : ∀ y ∈ s, ∀ i < n, HasDerivAt (V i) (X 1 y * V (i+1) y) y)
    (hx : ∀ y ∈ s, ∀ i, 1 ≤ i → i < n → HasDerivAt (X i) (X (i+1) y) y)
    (hy : x ∈ s) : iteratedDeriv n (V 0) x = formula V X n x := by
  induction n generalizing x with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    have he : iteratedDeriv n (V 0) =ᶠ[𝓝 x] formula V X n := by
      filter_upwards [hs.mem_nhds hy] with y hy'
      exact ih (by omega) (fun z hz i hi => hv z hz i (by omega))
        (fun z hz i hi hi' => hx z hz i hi (by omega)) hy'
    rw [iteratedDeriv_succ,he.deriv_eq]
    exact (derivative (by omega) (fun i hi => hv x hy i (by omega))
      (fun i hi hi' => hx x hy i hi (by omega))).deriv

theorem major {s : Set ℝ} {j : ℕ} (hs : IsOpen s) (hn : n ≤ 4)
    (hv : ∀ y ∈ s, ∀ i < n, HasDerivAt (V i) (X 1 y * V (i+1) y) y)
    (hx : ∀ y ∈ s, ∀ i, 1 ≤ i → i < n → HasDerivAt (X i) (X (i+1) y) y)
    (hy : x ∈ s) (hV : ∀ i ≤ n, |V i x| ≤ space u j i)
    (hX : ∀ i, 1 ≤ i → i ≤ n → |X i x| ≤ jet u i) :
    |iteratedDeriv n (V 0) x| ≤ chain (space u j) (jet u) n := by
  rw [rule hs hn hv hx hy]
  exact QuarticChain.bound (V := fun i => V i x) (X := fun i => X i x) hn hV hX

#print axioms derivative
#print axioms rule
#print axioms major
end
end Periodic.QuarticCompose

