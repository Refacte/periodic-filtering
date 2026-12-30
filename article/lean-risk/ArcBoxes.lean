import ArcGrowth
namespace Periodic.ArcBoxes
noncomputable section
open ArcGrowth
set_option maxHeartbeats 2400000

variable {t e a b T E A B k ℓ : ℝ} {j : ℕ}

/-- Local hypotheses stated on the two sets of arcs. The current cell
has actual arcs t,e and reference arcs T,E. The successor uses a,b,A,B. -/
structure Pair (ℓ : ℝ) (j : ℕ) (t e a b T E A B k : ℝ) : Prop where
  tBox : 0.11 ≤ t ∧ t ≤ 0.365
  eBox : 0.18 ≤ e ∧ e ≤ 0.27
  aBox : 0.11 ≤ a ∧ a ≤ 0.365
  bBox : 0.18 ≤ b ∧ b ≤ 0.27
  ref : 0.22 ≤ T ∧ t+T ≤ 0.640
  refE : 0.245 ≤ E ∧ E ≤ 0.255
  refA : 0.22 ≤ A ∧ A ≤ 0.27
  refB : 0.245 ≤ B ∧ B ≤ 0.255
  factor : 0 ≤ k-1 ∧ k-1 ≤ 1.125*ℓ
  first : j=0 → 0.30 ≤ t ∧ t ≤ 0.325 ∧ e ≤ 0.249 ∧ k-1 ≤ 0.77*ℓ
  balance : (1-a)^2=t^2+2*e-e^2+b^2
  flat : (1-A)^2=T^2+2*E-E^2+B^2
  product : a*(1-b)=k*e*(1-t)
  common : A*(1-B)=E*(1-T)

theorem step (h : Pair ℓ j t e a b T E A B k) : Step ℓ j (e-E) (t-T) (b-B) (a-A) := by
  rcases h with ⟨⟨tl,th⟩,⟨el,eh⟩,⟨al,ah⟩,⟨bl,bh⟩,⟨Tl,th'⟩,⟨El,Eh⟩,
    ⟨Al,Ah⟩,⟨Bl,Bh⟩,⟨kl,kh⟩,hf,ha,hA,hb,hB⟩
  let J := 2-a-A
  let u := (t+T)/J
  let v := (2-e-E)/J
  let w := (b+B)/J
  have j₀ : 1.365 ≤ J := by unfold J; linarith only [ah,Ah]
  have j₁ : J ≤ 1.67 := by unfold J; linarith only [al,Al]
  have hj : 0 < J := by linarith only [j₀]
  have hu : J*u=t+T := mul_div_cancel₀ _ hj.ne'
  have hv : J*v=2-e-E := mul_div_cancel₀ _ hj.ne'
  have hw : J*w=b+B := mul_div_cancel₀ _ hj.ne'
  have ul : 0.19 ≤ u := by
    apply (le_div_iff₀ hj).mpr
    linarith only [tl,Tl,j₁]
  have uh : u ≤ 0.470 := by
    apply (div_le_iff₀ hj).mpr
    linarith only [th',j₀]
  have vl : 0.88 ≤ v := by
    apply (le_div_iff₀ hj).mpr
    linarith only [eh,Eh,j₁]
  have vh : v ≤ 1.154 := by
    apply (div_le_iff₀ hj).mpr
    linarith only [el,El,j₀]
  have wl : 0 ≤ w := div_nonneg (by linarith only [bl,Bl]) hj.le
  have wh : w ≤ 0.385 := by
    apply (div_le_iff₀ hj).mpr
    linarith only [bh,Bh,j₀]
  have gl : 0.73 ≤ 1-b := by linarith only [bh]
  have gh : 1-b ≤ 0.82 := by linarith only [bl]
  have gn : 0 ≤ 1-b := by linarith only [gl]
  have hl : 0 ≤ ℓ := by linarith only [kl,kh]
  have en : 0 ≤ e := by linarith only [el]
  have tn : 0 ≤ 1-t := by linarith only [th]
  obtain ⟨d,r⟩ := subtract ha hA hb hB hj hu hv hw
  refine ⟨u,v,w,1-t+(1-b)*v,A+(1-b)*w,E-(1-b)*u,e*(1-t)*(k-1),
    ⟨by linarith only [ul],uh⟩,⟨by linarith only [vl],vh⟩,⟨wl,wh⟩,
    ?_,⟨?_,?_⟩,?_,⟨mul_nonneg (mul_nonneg en tn) kl,?_⟩,?_,d,r⟩
  · have v' := mul_le_mul gl vl (by norm_num) gn
    linarith only [th,v']
  · linarith only [Al,mul_nonneg gn wl]
  · have q : (1-b)*(b+B) ≤ 0.73*(0.27+0.255) := by
      have m₀ := mul_le_mul_of_nonneg_left Bh gn
      have m₁ := mul_nonneg (sub_nonneg.mpr bh) (show 0 ≤ 0.475-b by linarith only [bh])
      linarith only [m₀,m₁]
    have iw : (1-b)*w ≤ 0.281 := by
      apply (mul_le_mul_iff_right₀ hj).mp
      linarith only [congrArg (fun z => (1-b)*z) hw,q,j₀]
    linarith only [Ah,iw]
  · rw [abs_le]
    constructor
    · linarith only [El,mul_le_mul gh uh (by linarith only [ul] : 0 ≤ u) (by norm_num)]
    · linarith only [Eh,mul_le_mul gl ul (by norm_num) gn]
  · have q₀ := mul_le_mul eh (show 1-t ≤ 0.89 by linarith only [tl]) tn (by norm_num)
    have q₁ := mul_le_mul q₀ kh kl (by norm_num)
    linarith only [q₁,hl]
  · intro hj'
    obtain ⟨t₀,t₁,e₁,k₁⟩ := hf hj'
    have v' : 0.89 ≤ v := by
      apply (le_div_iff₀ hj).mpr
      linarith only [e₁,Eh,j₁]
    have q₀ := mul_le_mul e₁ (show 1-t ≤ 0.70 by linarith only [t₀]) tn (by norm_num)
    have q₁ := mul_le_mul q₀ k₁ kl (by norm_num)
    constructor
    · linarith only [t₁,mul_le_mul gl v' (by norm_num) gn]
    · linarith only [q₁,hl]

variable {t e T E k : ℕ → ℝ}

theorem excludes (hl : 0 ≤ ℓ) (hx : 0.30*ℓ < -(e 0-E 0))
    (hr : |t 0-T 0| ≤ 0.43*(-(e 0-E 0)))
    (hs : ∀ j : ℕ, (j:ℝ)*ℓ ≤ 0.20 →
      Pair ℓ j (t j) (e j) (t (j+1)) (e (j+1)) (T j) (E j) (T (j+1)) (E (j+1)) (k j)) :
    False := by
  apply obstruction (e:=fun j => e j-E j) (t:=fun j => t j-T j) hl hx hr
  intro j hj
  have h := hs j hj
  exact ⟨step h,by linarith only [h.bBox.2,h.refB.1]⟩

#print axioms step
#print axioms excludes
end
end Periodic.ArcBoxes
