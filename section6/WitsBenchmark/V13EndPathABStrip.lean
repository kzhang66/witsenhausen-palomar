/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABAngle

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

theorem strip_projection (h : StripData m U) (x : ℝ) (ht : |t| ≤ 0.084) :
    0.22*rDensity m U x <
      ∑ j, rWeight m U x j * Real.cos ((U j-clipped44 x)*t) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => rotate_weight h x ht j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←rDensity,←farTotal] at he
  linarith only [he,relative_far h x,real_weight_pos h x]

theorem strip_modulus (h : StripData m U) (hz : |z.im| ≤ 0.084) :
    0.22*(∑ j, ‖cWeight m U z j‖) < ‖cDensity m U z‖ := by
  have hh := mul_lt_mul_of_pos_right (strip_projection h z.re hz) (Real.exp_pos (z.im^2/2))
  rw [←rotated_mass,mul_assoc] at hh
  have ht := hh.trans_le (Complex.re_le_norm _)
  rw [norm_mul,tiltRotation,Complex.norm_exp_ofReal_mul_I,one_mul] at ht
  simp only [cWeight_norm h,←Finset.sum_mul]
  exact ht

theorem strip_nonzero (h : StripData m U) (hz : |z.im| ≤ 0.084) :
    cDensity m U z ≠ 0 :=
  norm_pos_iff.mp (lt_of_le_of_lt (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (strip_modulus h hz))

theorem receiver_modulus (h : StripData m U) (hz : |z.im| ≤ 0.084) :
    ‖cReceiver m U z‖ < 206 := by
  have hp := norm_pos_iff.mpr (strip_nonzero h hz)
  rw [cReceiver,norm_div,div_lt_iff₀ hp,cMoment]
  have hb : ‖∑ j, cWeight m U z j * (U j:ℂ)‖ ≤ 45*(∑ j, ‖cWeight m U z j‖) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.limits j) (norm_nonneg _)
  linarith only [hp,hb,strip_modulus h hz]

theorem strip_analytic (h : StripData m U) (hz : |z.im| ≤ 0.084) :
    AnalyticAt ℂ (cReceiver m U) z := by
  have hd : Differentiable ℂ (cDensity m U) := by unfold cDensity cWeight complexPhi;fun_prop
  have hn : Differentiable ℂ (cMoment m U) := by unfold cMoment cWeight complexPhi;fun_prop
  exact (hn.analyticAt z).div (hd.analyticAt z) (strip_nonzero h hz)

end Wits.Gaussian.V13.FixedPath
