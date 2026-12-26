/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZComplexT_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {f : ℝ → ℝ} {B r : ℝ} {F : ℂ → ℂ}

theorem DiskBound.sum_series (h : DiskBound f F B) (hx : |x| ≤ 1.001) :
    HasSum (fun k => x^k*tcoeff F k) (f x) := by
  let R : NNReal := ⟨3.5,by norm_num⟩
  have hR : 0 < R := show (0:ℝ)<3.5 by norm_num
  have hp := DifferentiableOn.hasFPowerSeriesOnBall (R := R) h.diff hR
  have hx' : (x:ℂ) ∈ Metric.eball 0 (R:ENNReal) := by
    rw [Metric.mem_eball,edist_dist,ENNReal.ofReal_lt_coe_iff dist_nonneg,dist_zero_right,
      Complex.norm_real,Real.norm_eq_abs]
    exact hx.trans_lt (by change (1.001:ℝ)<3.5;norm_num)
  have hs := Complex.hasSum_re (hp.hasSum hx')
  rw [zero_add,h.agrees x hx] at hs
  simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,
    ←Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,tcoeff,R] using! hs


end Wits.Gaussian.V13.FixedPath
