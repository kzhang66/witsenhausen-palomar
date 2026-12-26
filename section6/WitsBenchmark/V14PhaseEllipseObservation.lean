/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseTestBound
public import WitsBenchmark.V14PhaseEllipseStripIntegration
public import WitsBenchmark.V14PhaseEllipseContinuousSize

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

variable {θ u : ℝ} {v : Fin 14 → ℝ}

theorem continuous_test (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (u : ℝ) (i : Fin 13) (k : Fin 11) (q : Bool) : Continuous (actualTest θ v u i k q) := by
  have hc := fitted_continuous ht hv
  have hd := trueH_continuous ht hv i k
  unfold actualTest
  cases q <;> simp only [kernelReal,V13.Flow.D,V13.Flow.E,gauss,
    Bool.false_eq_true,if_false,if_true] <;> fun_prop

theorem test_integrable_real (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) : Integrable (actualTest θ v u i k q) :=
  test_integrable (continuous_test ht hv u i k q)
    (fun y => real_test_bound hu (true_bound ht hv y) (trueH_size ht hv y i k) q)

theorem complete_column (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hu : |u| ≤ 45) (i : Fin 13) (k : Fin 11) (q : Bool) :
    |observe (meshTest θ v u i k q) - observe (actualTest θ v u i k q)| < 1/10^9 ∧
    |observe (meshTest θ v u i k q) - ∫ y, actualTest θ v u i k q y| < 1/10^9 := by
  refine complete_observation hu (complex_test_bound ht hv hu i k q)
    (fun y => complex_test_cast θ v u y i k q) (continuous_test ht hv u i k q)
    (fun y => real_test_bound hu (true_bound ht hv y) (trueH_size ht hv y i k) q) ?_
  intro y hy
  exact test_change hu hy (true_bound ht hv y) (posterior_error ht hv hy)
    (column_error ht hv hy i k) (meshH_size ht hv i k) q

theorem complete_endpoint (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (hu : |u| ≤ 45) :
    |observe (rowPart true (meshFitted θ v) u) - observe (rowPart true (fitted θ v) u)| < 1/10^9 ∧
    |observe (rowPart true (meshFitted θ v) u) -
      ∫ y, rowPart true (fitted θ v) u y| < 1/10^9 := by
  have hc := fitted_continuous ht hv
  refine complete_observation hu (complex_end_bound ht hv hu)
    (fun y => complex_end_cast θ v u y) ?_
    (fun y => real_end_bound hu (true_bound ht hv y) y) ?_
  · unfold rowPart
    simp only [if_true,forceFactor,gauss]
    fun_prop
  intro y hy
  exact end_change hu hy (true_bound ht hv y) (mesh_bound ht hv y) (posterior_error ht hv hy)

end Ellipse

end Wits.Gaussian.V14.Phase
