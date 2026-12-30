import RateMargin
import RateTransfer
namespace Periodic.RateBlock
noncomputable section
open RateBase RateLog RateTransfer
set_option maxHeartbeats 2900000

/-- The array is indexed backwards from the final block. The arrays
X,Y stand at the entering knot and the center. The depths d,e are at
the center and the knot two steps to the right. k=n denotes block one. -/
structure Data (M : ℝ) (n : ℕ) (X Y d e : ℕ → ℝ) : Prop where
  start : X n ≤ dy (-level M n+2*bits (level M n)+15)
  enter : ∀ k < n, X k ^4 ≤ 625*(Y (k+1)+e (k+1))
  inner : ∀ k ≤ n, Y k ^4 ≤ 625*(X k+d k)
  de : ∀ k < n, e (k+1) ≤ dy (-4*level M k+8*bits (level M k)+48)
  dd : ∀ k ≤ n, d k ≤ dy (-4*shift M k+8*bits (level M k)+48)
  left : ∀ k ≤ n, dy (-4*shift M k-8*bits (level M k)-48) ≤ X k+d k
  right : ∀ k ≤ n, dy (-4*after M k-8*bits (level M k)-48) ≤ Y k+e k

variable {M : ℝ} {n k : ℕ} {X Y d e : ℕ → ℝ}

theorem middle (h : 4096 ≤ M) (a : Data M n X Y d e) (hk : k ≤ n)
    (hx : X k ≤ dy (-level M k+2*bits (level M k)+15)) :
    Y k ≤ dy (-shift M k+2*bits (level M k)+15) := by
  apply transfer _ (a.dd k hk) (a.inner k hk)
  apply hx.trans
  apply RateTransfer.mono
  linarith only [(RateMargin.valid h k).1,RateMargin.positive (RateBase.floor h k)]

theorem forward (h : 4096 ≤ M) (a : Data M n X Y d e) (hk : k ≤ n) :
    X k ≤ dy (-level M k+2*bits (level M k)+15) := by
  refine Nat.decreasingInduction (motive:=fun j _ => X j ≤ dy (-level M j+2*bits (level M j)+15)) ?_ a.start hk
  intro k hk ih
  exact transfer ((middle h a hk ih).trans (RateTransfer.mono (RateMargin.between h k)))
      (a.de k hk) (a.enter k hk)

theorem scaled (h : 4096 ≤ M) (a : Data M n X Y d e) (hk : k ≤ n) :
    dy (-2*level M n) < d k ∧ dy (-2*level M n) < e k := by
  have hx := forward h a hk
  have hy := middle h a hk hx
  obtain ⟨g,j⟩ := RateMargin.two h k
  obtain ⟨f,b⟩ := RateMargin.valid h k
  have t := RateMargin.endpoints h k
  have m := ordered h hk
  have p := RateBase.floor h k
  constructor
  · exact lt_of_lt_of_le (RateTransfer.strict (by linarith only [t,f,m]))
      (recover hx (a.left k hk) g)
  · exact lt_of_lt_of_le (RateTransfer.strict (by linarith only [t,f,b,m,p]))
      (recover hy (a.right k hk) j)

theorem high (h : 4096 ≤ M) (a : Data M n X Y d e)
    {D : ℝ} (hw : D ≤ dy (-(M/4*16^(n+1)))) (hk : k ≤ n) :
    D < d k ∧ D < e k := by
  have hp := hw.trans (RateTransfer.mono (show -(M/4*16^(n+1)) ≤ -2*level M n by
    linarith only [size h n]))
  exact ⟨hp.trans_lt (scaled h a hk).1,hp.trans_lt (scaled h a hk).2⟩

#print axioms middle
#print axioms forward
#print axioms scaled
#print axioms high
end
end Periodic.RateBlock
