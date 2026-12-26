/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17SharpPaid

@[expose] public section

/-! E.17, risk tables, step 2: bounds of the posterior mean at the shifted observation `x-s`, where
`s*y` is the excess of the log ratio over the node `β`. The odds at `x-s` with the ratio `exp (β+s*y)`
are `exp (β+y*x-y²/2)`, so every bound is independent of the position between two nodes. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
set_option maxHeartbeats 1000000
set_option autoImplicit false
variable {Φ : Measure ℝ} {v y r β s S x l H e f a b c d p n q w : ℝ}

/-- The share of the far packet at the node. -/
def shareAt (β y x : ℝ) : ℝ := lone (Real.exp (β+y*x-y^2/2))

theorem shareAt_range (β y x : ℝ) : 0 ≤ shareAt β y x ∧ shareAt β y x < 1 := lone_range (Real.exp_pos _).le

theorem odds_shift (β y x s : ℝ) : Adjacent.odds (Real.exp (β+s*y)) y (x-s) = Real.exp (β+y*x-y^2/2) := by
  unfold Adjacent.odds
  rw [←Real.exp_add]
  ring_nf

theorem edge_up (h : sharpPacket v Φ y r) (hv : v < 2) (hl : 1 ≤ l) (h₁ : l ≤ y) (h₂ : y ≤ H)
    (s₀ : 0 ≤ s) (hr : r ≤ Real.exp (β+s*y)) (hs : s ≤ S) (hx : S ≤ x) (hx' : x ≤ l+1.65)
    (f₀ : 0 ≤ f) (hf : f ≤ shareAt β y x) (he : shareAt β y x ≤ e)
    (ha : hiA x ≤ a) (p₀ : 0 ≤ p) (n₀ : 0 ≤ n) (hb : p-n ≤ loB (x-S))
    (hc : hiA (x-l) ≤ c) (d₀ : 0 ≤ d) (hd : hiB (max (H-x+S) (x-l)) ≤ d) :
    post Φ (x-s) ≤ H*e+v/(1-v/2)*(max (a+H*e*n-l*f*p) 0*(1-f)+max (c+H*(1-f)*d) 0*e)+
      8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 := by
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have l₀ : 0 ≤ l := zero_le_one.trans hl
  have y₀ : 0 ≤ y := l₀.trans h₁
  have H₀ := y₀.trans h₂
  have z₀ : 0 ≤ x-s := by linarith only [hs,hx]
  have k₁ := (h (x-s) ⟨z₀,by linarith only [hx',h₁,s₀]⟩).2
  have k₂ := double_order hu hw (hl.trans h₁) r₀ hr (x-s)
  obtain ⟨m,m₀,m₁,⟨_,hD⟩,hF,_⟩ := likelihood_box hu (x-s)
  obtain ⟨k,n₂,n₁,⟨_,hE⟩,_,hG⟩ := likelihood_box hw (x-s-y)
  rw [abs_of_nonneg z₀] at hF
  have t₀ := (Real.exp_pos (β+s*y)).le
  have hq := double_equation U V t₀ y (x-s)
  have ho := odds_shift β y x s
  have o₀ : 0 ≤ Adjacent.odds (Real.exp (β+s*y)) y (x-s) := by rw [ho];exact (Real.exp_pos _).le
  have hy : |x-s-y| ≤ max (H-x+S) (x-l) := abs_le.mpr
    ⟨by linarith only [h₂,hs,le_max_left (H-x+S) (x-l)],
      le_trans (by linarith only [h₁,s₀]) (le_max_right _ _)⟩
  have e₀ : 0 ≤ e := (shareAt_range β y x).1.trans he
  have k₃ := high_real (e:=e) (f:=f) hu.pos hv o₀ hq (hu.lower _) (hw.lower _) m₀ m₁ n₂ n₁
    (hD.trans (mul_le_mul_of_nonneg_right ((hiA_mono (by linarith only [s₀])).trans ha) m₀)) hF
    (hE.trans (mul_le_mul_of_nonneg_right ((hiA_mono (by linarith only [s₀,h₁])).trans hc) n₂))
    (hG.trans (add_le_add_right (mul_le_mul_of_nonneg_right ((hiB_mono (abs_nonneg _) hy).trans hd) n₂) 1))
    f₀ (by rw [ho];exact hf) (by rw [ho];exact he) l₀ h₁ h₂
  have k₄ : 8*cab y*Real.exp (4.2*(x-s-y-1.65))/0.9949 ≤ 8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 :=
    div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (cab_order h₂) (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [h₁,s₀])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos H₀))) (by norm_num)
  have b₀ : p-n ≤ loB (x-s) := hb.trans (loB_mono (sub_nonneg.mpr hx) (by linarith only [hs]))
  have fe : l*f ≤ H*e := mul_le_mul (h₁.trans h₂) (hf.trans he) f₀ H₀
  have lf : 0 ≤ l*f := mul_nonneg l₀ f₀
  have k₅ : max (a-min (l*f*loB (x-s)) (H*e*loB (x-s))) 0 ≤ max (a+H*e*n-l*f*p) 0 := by
    apply max_le_max _ le_rfl
    have k₆ : l*f*p-H*e*n ≤ min (l*f*loB (x-s)) (H*e*loB (x-s)) := by
      apply le_min
      · linarith only [mul_le_mul_of_nonneg_left b₀ lf,mul_le_mul_of_nonneg_right fe n₀]
      linarith only [mul_le_mul_of_nonneg_left b₀ (lf.trans fe),mul_le_mul_of_nonneg_right fe p₀]
    linarith only [k₆]
  have hK : 0 ≤ v/(1-v/2) := div_nonneg hu.pos (by linarith only [hv])
  have f₁ : 0 ≤ 1-f := by linarith only [hf,(shareAt_range β y x).2]
  rw [max_eq_left d₀] at k₃
  have k₇ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right k₅ f₁)
    (le_refl (max (c+H*(1-f)*d) 0*e))) hK
  linarith only [k₁,k₂,k₃,k₄,k₇]

theorem edge_lo (h : sharpPacket v Φ y r) (hv : v < 2) (hl : 1 ≤ l) (h₁ : l ≤ y) (h₂ : y ≤ H)
    (s₀ : 0 ≤ s) (hr : Real.exp (β+s*y) ≤ r) (hs : s ≤ S) (hx : S ≤ x) (hx' : x ≤ l)
    (f₀ : 0 ≤ f) (hf : f ≤ shareAt β y x) (he : shareAt β y x ≤ e) (e₁ : e ≤ 1)
    (hb : hiB x ≤ b) (b₀ : 0 ≤ b) (ha : a ≤ loA (x-S)) (hc : -c ≤ loA (x-S-H))
    (p₀ : 0 ≤ p) (n₀ : 0 ≤ n) (hd : p-n ≤ loB (l-x)) :
    l*f-v/(1-v/2)*(max (H*e*b-a) 0*(1-f)+max (c+H*(1-f)*n-l*(1-e)*p) 0*e)-
      8*cab H*Real.exp (-4.2*(x-S+1.65))/0.9949 ≤ post Φ (x-s) := by
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have l₀ : 0 ≤ l := zero_le_one.trans hl
  have y₀ : 0 ≤ y := l₀.trans h₁
  have H₀ := y₀.trans h₂
  have z₀ : 0 ≤ x-s := by linarith only [hs,hx]
  have k₁ := (h (x-s) ⟨z₀,by linarith only [hx',h₁,s₀]⟩).1
  have t₀ := (Real.exp_pos (β+s*y)).le
  have k₂ := double_order hu hw (hl.trans h₁) t₀ hr (x-s)
  obtain ⟨m,m₀,m₁,⟨hD,_⟩,_,hF⟩ := likelihood_box hu (x-s)
  obtain ⟨k,n₂,n₁,⟨hE,_⟩,hG,_⟩ := likelihood_box hw (x-s-y)
  rw [abs_of_nonneg z₀] at hF
  have hq := double_equation U V t₀ y (x-s)
  have ho := odds_shift β y x s
  have o₀ : 0 ≤ Adjacent.odds (Real.exp (β+s*y)) y (x-s) := by rw [ho];exact (Real.exp_pos _).le
  have hy : l-x ≤ |x-s-y| := le_trans (by linarith only [h₁,s₀]) (neg_le_abs _)
  have e₀ : 0 ≤ e := (shareAt_range β y x).1.trans he
  have k₃ := low_real (e:=e) (f:=f) hu.pos hv o₀ hq (hu.lower _) (hw.lower _) m₀ m₁ n₂ n₁
    ((mul_le_mul_of_nonneg_right (ha.trans (loA_mono (by linarith only [hs]))) m₀).trans hD)
    (hF.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      ((hiB_mono z₀ (by linarith only [s₀])).trans hb) m₀) 1))
    ((mul_le_mul_of_nonneg_right (hc.trans (loA_mono (by linarith only [hs,h₂]))) n₂).trans hE)
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (hd.trans (loB_mono (sub_nonneg.mpr hx') hy)) n₂) 1).trans hG)
    f₀ (by rw [ho];exact hf) (by rw [ho];exact he) e₁ l₀ h₁ h₂
  have k₄ : 8*cab y*Real.exp (-4.2*(x-s+1.65))/0.9949 ≤ 8*cab H*Real.exp (-4.2*(x-S+1.65))/0.9949 :=
    div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (cab_order h₂) (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [hs])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos H₀))) (by norm_num)
  have f₁ : 0 ≤ 1-f := by linarith only [hf,(shareAt_range β y x).2]
  have e₂ : 0 ≤ 1-e := sub_nonneg.mpr e₁
  have fe : l*f ≤ H*e := mul_le_mul (h₁.trans h₂) (hf.trans he) f₀ H₀
  have fe' : l*(1-e) ≤ H*(1-f) := mul_le_mul (h₁.trans h₂) (by linarith only [hf,he]) e₂ H₀
  have k₅ : -max (H*e*b-a) 0 ≤ min (a-max (l*f*b) (H*e*b)) 0 := by
    rw [max_eq_right (mul_le_mul_of_nonneg_right fe b₀)]
    apply le_min
    · linarith only [le_max_left (H*e*b-a) 0]
    linarith only [le_max_right (H*e*b-a) 0]
  have k₆ : -max (c+H*(1-f)*n-l*(1-e)*p) 0 ≤ min (-c+min (l*(1-e)*(p-n)) (H*(1-f)*(p-n))) 0 := by
    apply le_min _ (by linarith only [le_max_right (c+H*(1-f)*n-l*(1-e)*p) 0])
    have k₇ : l*(1-e)*p-H*(1-f)*n ≤ min (l*(1-e)*(p-n)) (H*(1-f)*(p-n)) := by
      apply le_min
      · linarith only [mul_le_mul_of_nonneg_right fe' n₀]
      linarith only [mul_le_mul_of_nonneg_right fe' p₀]
    linarith only [k₇,le_max_left (c+H*(1-f)*n-l*(1-e)*p) 0]
  have hK : 0 ≤ v/(1-v/2) := div_nonneg hu.pos (by linarith only [hv])
  have k₈ := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right k₅ f₁)
    (mul_le_mul_of_nonneg_right k₆ e₀)) hK
  linarith only [k₁,k₂,k₃,k₄,k₈]

/-- Crude bound up to the remote packet. -/
theorem edge_wide (h : sharpPacket v Φ y r) (hl : 1 ≤ l) (h₁ : l ≤ y) (h₂ : y ≤ H)
    (s₀ : 0 ≤ s) (hs : s ≤ x) (hx' : x ≤ l+1.65) :
    post Φ (x-s) ≤ H+1/2+8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 := by
  obtain ⟨_,_,r₀,U,V,hU,hV,hu,hw,h⟩ := h
  letI := hU
  letI := hV
  have y₀ : 0 ≤ y := zero_le_one.trans (hl.trans h₁)
  have k₁ := (h (x-s) ⟨sub_nonneg.mpr hs,by linarith only [hx',h₁,s₀]⟩).2
  have k₂ := (hu.strip.mean (x-s)).2
  have k₃ := (hw.strip.mean (x-s-y)).2
  have hp := doubleP_in U V r₀ y (x-s)
  have k₄ : doubleH U V r y (x-s) ≤ y+1/2 := by
    unfold doubleH Adjacent.mix
    have k₅ := mul_le_mul_of_nonneg_left (show post U (x-s) ≤ y+1/2 by linarith only [k₂,y₀])
      (sub_nonneg.mpr hp.2.le)
    have k₆ := mul_le_mul_of_nonneg_left (show y+post V (x-s-y) ≤ y+1/2 by linarith only [k₃]) hp.1
    linarith only [k₅,k₆]
  have k₇ : 8*cab y*Real.exp (4.2*(x-s-y-1.65))/0.9949 ≤ 8*cab H*Real.exp (4.2*(x-l-1.65))/0.9949 :=
    div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left (cab_order h₂) (by norm_num))
      (Real.exp_le_exp.mpr (by linarith only [h₁,s₀])) (Real.exp_pos _).le
      (mul_nonneg (by norm_num) (cab_pos (y₀.trans h₂)))) (by norm_num)
  linarith only [k₁,k₄,k₇,h₂]

theorem edge_last (h : sharpPacket v Φ y r) (s₀ : 0 ≤ s) (hs : s ≤ x) : post Φ (x-s) ≤ 2*x+11 := by
  have := h.2.1 (x-s)
  rw [abs_of_nonneg (sub_nonneg.mpr hs)] at this
  linarith only [this,le_abs_self (post Φ (x-s)),s₀]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end
