/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayTail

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

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

theorem survival (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (hr : R h u ≤ 0.24) :
    let P := noise.real (Iic (-1.45));
    -4.2/2.30 < -Real.sqrt (0.24/P) ∧ -Real.sqrt (0.24/P) ≤ h (u + -1.45)-u := by
  let S := Iic (-1.45:ℝ)
  let P := noise.real S
  have hp : 0.073 < P := tail_145
  have hp' : 0 < P := by linarith only [hp]
  change -4.2/2.30 < -Real.sqrt (0.24/P) ∧ -Real.sqrt (0.24/P) ≤ _
  constructor
  · have ha := (Real.sqrt_lt' (by norm_num : (0:ℝ)<4.2/2.30)).mpr
      ((div_lt_iff₀ hp').mpr (by linarith only [hp]) : 0.24/P < (4.2/2.30)^2)
    linarith only [ha]
  by_cases hh : 0 ≤ h (u + -1.45)-u
  · exact le_trans (neg_nonpos.mpr (Real.sqrt_nonneg _)) hh
  let k := (u-h (u + -1.45))^2
  have hi : Integrable (S.indicator (fun _ => k)) noise :=
    (integrable_const k).indicator measurableSet_Iic
  have hu : ∀ z, S.indicator (fun _ => k) z ≤ (u-h (u+z))^2 := by
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      have hx' : h (u+z) ≤ h (u + -1.45) := hm (add_le_add le_rfl hz)
      exact pow_le_pow_left₀ (by linarith only [hh] : 0 ≤ u-h (u + -1.45))
        (by linarith only [hx']) 2
    rw [indicator_of_notMem hz]
    exact sq_nonneg _
  have he := (integral_mono hi (R_integrable hc hb hg u) hu).trans hr
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_comm] at he
  have hm' := Real.le_sqrt_of_sq_le ((le_div_iff₀ hp').mpr he : (u-h (u + -1.45))^2 ≤ 0.24/P)
  linarith only [hm']

end Near
end Wits.Gaussian.V14.Saving
