/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14PhaseEllipseTotal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ y : ℝ} {v : Fin 14 → ℝ}

def moment (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  ∑ i, filtered θ v i y id
def meshMoment (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  ∑ i, meshFiltered θ v i y id
def fitted (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  moment θ v y / density θ v y
def meshFitted (θ : ℝ) (v : Fin 14 → ℝ) (y : ℝ) :=
  meshMoment θ v y / rDensity (moveM θ v) (moveU θ v) y

theorem mesh_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (y : ℝ) : |meshFitted θ v y| ≤ 45 := by
  have h := moved_strip ht hv
  have hp := real_weight_pos h y
  have he : meshMoment θ v y = ∑ p, rWeight (moveM θ v) (moveU θ v) y p*moveU θ v p := by
    simp only [meshMoment,meshFiltered,Fintype.sum_prod_type,rWeight,id_eq,mul_assoc]
  rw [meshFitted,abs_div,abs_of_pos hp,div_le_iff₀ hp,he,rDensity,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul,abs_of_pos (V13.FixedPath.weight_pos h y p),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.limits p) (V13.FixedPath.weight_pos h y p).le

theorem posterior_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) :
    |meshFitted θ v y - fitted θ v y| < 1/10^31 := by
  have hp := (Real.exp_pos _).trans (continuous_floor ht hv hy)
  have hg := real_weight_pos (moved_strip ht hv) y
  have he := mass_error ht hv hy
  have hm : |meshMoment θ v y-moment θ v y| < (1/10^34)*47*density θ v y :=
    filtered_bound ht hv hy (signal_conditions ht hv) (by norm_num)
  have hi : (meshFitted θ v y - fitted θ v y)*density θ v y =
      meshMoment θ v y-moment θ v y -
      meshFitted θ v y*(rDensity (moveM θ v) (moveU θ v) y-density θ v y) := by
    rw [sub_mul,fitted,div_mul_cancel₀ _ hp.ne',mul_sub,meshFitted,div_mul_cancel₀ _ hg.ne']
    ring
  refine lt_of_mul_lt_mul_right ?_ hp.le
  rw [←abs_of_pos hp] -- preserve the magnitude in the product
  rw [←abs_mul,hi,abs_of_pos hp]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  have hq := mul_le_mul (mesh_bound ht hv y) he.le (abs_nonneg _) (by norm_num)
  linarith only [hm,hq,hp]


end Ellipse

end Wits.Gaussian.V14.Phase
