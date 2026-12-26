/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInParts

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def negSide (H : ℝ → ℝ) (z : ℝ) := min (H z) 0

theorem left_credit (hd : Differentiable ℝ H) (hm : Monotone H)
    (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hb : ∀ z, HasDerivAt β (δ z) z) (hc : Continuous δ)
    (hab : a ≤ b) (hn : ∀ z ∈ Icc a b, 0 ≤ β z)
    (hl : β a=0) (hr : β b*H b=0) (hu : H b ≤ 0) :
    (∫ z in a..b, credit β δ (negSide H) g z) ≤ 0 := by
  have ht := gap_average hd hg hb hc hab hn
  rw [hl,hr,zero_mul,zero_mul,zero_mul,sub_zero] at ht
  apply le_trans (le_of_eq _) ht
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro z hz
  unfold credit negSide
  rw [min_eq_left ((hm hz.2).trans hu)]

theorem right_credit (hm : Monotone H) (hab : a ≤ b) (hl : 0 ≤ H a) :
    (∫ z in a..b, credit β δ (negSide H) g z) = 0 := by
  apply Eq.trans _ (show (∫ _z in a..b, (0:ℝ))=0 by simp)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  intro z hz
  unfold credit negSide
  rw [min_eq_right (hl.trans (hm hz.1))]
  simp [rate]

theorem negative_credit (hd : Differentiable ℝ H) (hm : Monotone H)
    (hg : ∀ z, 0 ≤ deriv H z+H z*(H z+g))
    (hb : ∀ z, HasDerivAt β (δ z) z) (hc : Continuous δ)
    (hab : a ≤ b) (hn : ∀ z ∈ Icc a b, 0 ≤ β z) (hl : β a=0) (hr : β b=0) :
    (∫ z in a..b, credit β δ (negSide H) g z) ≤ 0 := by
  rcases le_total 0 (H a) with h|h
  · exact (right_credit hm hab h).le
  rcases le_total (H b) 0 with h'|h'
  · exact left_credit hd hm hg hb hc hab hn hl (by rw [hr,zero_mul]) h'
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hd.continuous.continuousOn ⟨h,h'⟩
  have hi := credit_cont (β:=β) (g:=g) (H:=negSide H)
    (continuous_iff_continuousAt.mpr (fun z => (hb z).continuousAt)) hc (hd.continuous.min continuous_const)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi.intervalIntegrable a x)
    (hi.intervalIntegrable x b),right_credit hm hx.2 he.ge,add_zero]
  exact left_credit hd hm hg hb hc hx.1 (fun z hz => hn z ⟨hz.1,hz.2.trans hx.2⟩)
    hl (by rw [he,mul_zero]) he.le

end Wits.Gaussian.Local.Low.Incoming
