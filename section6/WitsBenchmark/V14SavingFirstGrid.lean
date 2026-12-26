/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCenter

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem sine_discrepancy : Monotone (fun e => e-sin (freq*e)/freq) := by
  apply monotone_of_hasDerivAt_nonneg (f':=fun e => 1-cos (freq*e))
  · intro e
    have he := (((hasDerivAt_id' e).const_mul freq).sin.div_const freq)
    simpa only [mul_one,mul_div_cancel_right₀ _ freq_pos.ne'] using (hasDerivAt_id' e).fun_sub he
  exact fun x => sub_nonneg.mpr (Real.cos_le_one _)

def firstGrid (v d a b : ℝ) :=
  (0.35-v)*(1-cos (freq*(if v ≤ 0.35 then a else b)))+
    0.08*d*(a-sin (freq*a)/freq)+0.04*a^2

theorem first_grid (hV : V ≤ v) (hd : 0 ≤ d) (hD : d ≤ D)
    (ha : 0 ≤ a) (he : a ≤ e) (he' : e ≤ b) (hb : b ≤ 1.94) :
    firstGrid v d a b ≤ first V D e := by
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left hV 0.35)
    (sub_nonneg.mpr (Real.cos_le_one (freq*e)))
  have h₂ : 0 ≤ a-sin (freq*a)/freq := by simpa using sine_discrepancy ha
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 0.08))
    (sine_discrepancy he) h₂ (by have := hd.trans hD; positivity)
  unfold firstGrid first
  apply add_le_add _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha he 2) (by norm_num))
  apply add_le_add _ h₃
  apply le_trans _ h₁
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (cos_monotone ha (he'.trans hb) he) _)
      (sub_nonneg.mpr h)
  exact mul_le_mul_of_nonpos_left (sub_le_sub_left (cos_monotone (ha.trans he) hb he') _)
    (sub_nonpos.mpr (le_of_not_ge h))

theorem lower_grid (hf : Forced f) (ho : Wits.Opt 0.04 f r u)
    (hV : f u ≤ v) (hd : 0 ≤ d) (hD : d ≤ u-r)
    (ha : 0 ≤ a) (he : a ≤ e) (he' : e ≤ b) (hb : b ≤ 1.94) :
    max 0 (firstGrid v d a b) ≤ C f r u e :=
  max_le (C_sign ho e) ((first_grid hV hd hD ha he he' hb).trans
    (first_price hf ho (ha.trans he) (he'.trans hb)))

end Wits.Gaussian.V14.Saving
