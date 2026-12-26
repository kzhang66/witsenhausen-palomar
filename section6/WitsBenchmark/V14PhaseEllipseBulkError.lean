/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseBulk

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

theorem scaled_difference {a b p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : |a| ≤ 10^4*q) (hab : |a-b| < p/10^27) (hd : |q-p| < p/10^34) :
    |a/q-b/p| < 1/10^25 := by
  have he : a/q-b/p = ((a-b)-(a/q)*(q-p))/p := by field_simp;ring
  have hh : |a/q| ≤ 10^4 := by rw [abs_div,abs_of_pos hq,div_le_iff₀ hq];exact ha
  rw [he,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul]
  linarith only [hab,mul_le_mul hh hd.le (abs_nonneg _) (by norm_num),hp]

theorem unscaled_bulk (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |meshFiltered θ v i y (drow y (meshFitted θ v y))-
      filtered θ v i y (drow y (fitted θ v y))| < density θ v y/10^27 := by
  have hg := drow_conditions ht hv hy (mesh_bound ht hv y)
  have he := per_cell ht hv hg (by norm_num) i y
  have hr := drow_change (h:=meshFitted θ v y) (h':=fitted θ v y) ht hv hy i
  have hd := continuous_floor ht hv hy
  have hp := (Real.exp_pos _).trans hd
  have hm := mul_lt_mul_of_pos_right (posterior_error ht hv hy) hp
  have hq := gaussian_far_size.trans (div_lt_div_of_pos_right hd (by norm_num))
  refine (abs_sub_le _ (filtered θ v i y (drow y (meshFitted θ v y))) _).trans_lt ?_
  linarith only [he,hr,hq,hm,hp,density_le ht hv y i]

theorem normalized_bulk (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |meshFiltered θ v i y (drow y (meshFitted θ v y)) /
        rDensity (moveM θ v) (moveU θ v) y -
      filtered θ v i y (drow y (fitted θ v y)) / density θ v y| < 1/10^25 :=
  scaled_difference ((Real.exp_pos _).trans (continuous_floor ht hv hy))
    (real_weight_pos (moved_strip ht hv) _)
    (mesh_size ht hv (drow_conditions ht hv hy (mesh_bound ht hv y)).1 (by norm_num) y i)
    (unscaled_bulk ht hv hy i) (mass_error ht hv hy)

/-- V14, line 7197. This compares the individual bulk terms after
normalization by their own posterior densities, including the refit. -/
theorem bulk_kernel_error (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hy : |y| ≤ 57) (i : Fin 13) :
    |(∑ j, moveM θ v (i,j)*V13.Flow.D (meshFitted θ v y) y (moveU θ v (i,j))) /
        rDensity (moveM θ v) (moveU θ v) y -
      (∫ x in displaced θ v i.castSucc..displaced θ v i.succ,
        sourcePdf x*V13.Flow.D (fitted θ v y) y (raised θ v i x)) / density θ v y| < 1/10^25 := by
  simpa only [meshFiltered,filtered,sourceIntegral,drow_identity]
    using normalized_bulk ht hv hy i

end Ellipse

end Wits.Gaussian.V14.Phase
