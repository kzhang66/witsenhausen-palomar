/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleTiling_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {F : ℂ → ℂ} {A : ℤ → ℝ}

theorem axis_integrable (h : StripCap F A) : Integrable (realAxis F) := by
  have hs : Summable (fun j : ℤ => ∫ x in tile j, ‖realAxis F x‖) := by
    simp_rw [tile_change]
    simpa only [sample_zero] using tile_summable h
  have hi := integrableOn_iUnion_of_summable_integral_norm (s:=tile)
    (fun j => (along_axis h).integrableOn_Icc.mono_set Ioc_subset_Icc_self) hs
  rwa [tile_cover,integrableOn_univ] at hi

theorem mean_integral (h : StripCap F A) :
    average (wrapped F 0) = ∫ x, realAxis F x := by
  have hi (j : ℤ) : IntegrableOn (sample F 0 j) (Ioc (0:ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun t => (sample_deriv h 0 j t).continuousAt).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hh := integral_iUnion (s:=tile) (fun _ => measurableSet_Ioc) tile_disjoint
    (axis_integrable h).integrableOn
  rw [tile_cover,setIntegral_univ] at hh
  unfold average wrapped
  rw [intervalIntegral.integral_of_le zero_le_one,←
    integral_tsum_of_summable_integral_norm hi (tile_summable h),hh]
  simp_rw [tile_change,sample_zero]

def meshSum (F : ℂ → ℂ) := ∑' j : ℤ, realAxis F j

theorem mesh_summable (h : StripCap F A) :
    Summable (fun j : ℤ => realAxis F j) := by
  simpa only [sample_zero,add_zero] using sample_sum h 0 (t:=0) (by norm_num)

theorem mesh_error (h : StripCap F A) (k : ℕ) :
    |meshSum F - ∫ x, realAxis F x| ≤
      multiplier (2*(k+1)) * (∑' j : ℤ, A j)/24^(k+1) := by
  have hh := wrapped_error h k 0
  rw [mean_integral h] at hh
  simpa only [wrapped,sample_zero,add_zero,meshSum] using hh

end Wits.Gaussian.Reference.Rule
