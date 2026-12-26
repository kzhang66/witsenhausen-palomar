/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.BoxMoment

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inline1136
open Parameters TableBound
set_option maxHeartbeats 1450000

theorem tail_vanish (n : ℕ) :
    Tendsto (fun z : ℝ => z^n*bell z) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul unitFactor
  rw [mul_zero] at ht
  have hp : 0 < unitFactor := by unfold unitFactor;positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
    rw [bell_eq,Quad.shape];positivity
  filter_upwards [eventually_ge_atTop (2:ℝ)] with z hz
  rw [bell_eq,mul_left_comm]
  have he : -(z^2/2) ≤ -z := by nlinarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (pow_nonneg (by linarith) _)) hp.le

theorem tail_eq (n : ℕ) (c : ℝ) :
    (∫ z in Ici c, z^n ∂noise) = ∫ z in Ioi c, z^n*bell z := by
  rw [← integral_indicator measurableSet_Ici,noise,integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← integral_Ici_eq_integral_Ioi,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ici c <;> simp [hz,bell,mul_comm]

theorem moment_rec (n : ℕ) (c : ℝ) :
    (∫ z in Ici c, z^(n+2) ∂noise) =
      c^(n+1)*bell c+((n:ℝ)+1)*(∫ z in Ici c, z^n ∂noise) := by
  have hv (z : ℝ) : HasDerivAt bell (-z * bell z) z := by
    have he : bell = (fun x => unitFactor * W x 0) := funext (normalize 0)
    rw [he]
    convert (WD z 0).const_mul unitFactor using 1
    ring
  have hu (z : ℝ) : HasDerivAt (fun x => x^(n+1)) (((n:ℝ)+1)*z^n) z := by
    simpa using (hasDerivAt_id' z).fun_pow (n+1)
  have hd (z : ℝ) : HasDerivAt (fun x => x^(n+1)*bell x)
      (((n:ℝ)+1)*(z^n*bell z)-z^(n+2)*bell z) z := by
    convert (hu z).mul (hv z) using 1
    ring
  have h₁ : Integrable (fun z : ℝ => (n+1:ℝ)*(z^n*bell z)) :=
    (Transfer.normal_int n).const_mul _
  have h₂ : Integrable (fun z : ℝ => z^(n+2)*bell z) := Transfer.normal_int _
  have h₃ : Integrable (fun z : ℝ => (n+1:ℝ)*(z^n*bell z)-z^(n+2)*bell z) := h₁.sub h₂
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := c) (fun z _ => hd z)
    h₃.integrableOn (tail_vanish _)
  rw [integral_sub h₁.integrableOn h₂.integrableOn,integral_const_mul] at he
  rw [tail_eq,tail_eq]
  linarith

end Wits.Gaussian.V14.Inline1136
