/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYComparison_T
public import Wits.Central

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
  (h₀ : v 0 = 0) (h₇ : v 7 = 0) (h₁ : v 13 = 0)

def sharpQ (v : Fin 14 → ℝ) := Real.sqrt (6.24*speedZero v^2)
def sharpG (v : Fin 14 → ℝ) := Real.sqrt (0.000430*speedZero v^2)

include ht hv h₀ h₇ h₁ in
theorem sharp_switch (hr : phaseResiduals θ) (hi : allInclusions θ v) :
    0.0535*speedZero v^2-5*rowLimit*sharpQ v-seamLimit*(1.01*speedZero v) ≤
        actualL θ v 1-actualL θ v 0 := by
  have h := comparison_of_inputs ht hv h₇ hr hi
  have he := gram_lift (trial_joined h₀ h₁ θ) sourcePdf_cont sourcePdf_pos
    (trial_width ht hv) (profile_smooth θ) 0.04 (B:=0.0535*speedZero v^2)
    (e:=2*sharpQ v*(2.5*rowLimit)+1.01*seamLimit*speedZero v)
    (fun x hx a ha => (energy_limits hi x hx a ha).2)
  unfold actualL
  rw [show 0.0535*speedZero v^2-5*rowLimit*sharpQ v-seamLimit*(1.01*speedZero v) =
    0.0535*speedZero v^2-(2*sharpQ v*(2.5*rowLimit)+1.01*seamLimit*speedZero v) by ring]
  apply he
  intro x hx
  have hx₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
  have hz := tight_weight (trialCells θ v) sourcePdf_pos 0.04 x weights12 h.v0 h.zeta h.size
    (fun k hk => (tight_ratio ht hv h₇ 0 hx₀ k hk).1)
    (fun k hk => (tight_ratio ht hv h₇ x hx k hk).2) h.residual
  apply initial_bound sourcePdf_cont sourcePdf_pos (trial_width ht hv x hx)
    (trial_width ht hv 0 hx₀) 0.04 (h.ordinary x hx) _ hz
  have hh := q_norm_sq ht hv x hx
  exact Real.le_sqrt_of_sq_le hh

include ht hv h₀ h₇ h₁ in
theorem sharp_direction (hm : Measurable T) (ha : permitted θ v T L)
    (hr : phaseResiduals θ) (hi : allInclusions θ v) :
    -(5*rowLimit+2*sharpG v)*actualW θ v T ≤ deriv (physicalF θ v T) 0 := by
  have h := comparison_of_inputs ht hv h₇ hr hi
  have he := terminal_norm (trial_joined h₀ h₁ θ) sourcePdf_cont sourcePdf_pos (trial_width ht hv)
    (profile_smooth θ) 0.04 (h.ordinary 1 (right_mem_Icc.mpr zero_le_one)) (d:=sharpG v)
    (response_norm hi)
  have hw : 0 ≤ actualW θ v T := Real.sqrt_nonneg _
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right he hw]) (physical_direction ht hv hm ha)

end Wits.Gaussian.V13.FixedPath
