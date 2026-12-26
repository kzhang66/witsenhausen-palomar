/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWDifferentiable
public import WitsBenchmark.V13EndPathWRefit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem measurable_reference {g : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry g)) :
    Measurable (fun y => referenceW (g y)) := by
  simp only [referenceW,intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact hc.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_fit (θ : ℝ) : Measurable (fitted0 θ) := by
  have hr (i : Fin 13) : Continuous (Function.uncurry (fun y => rowMass θ y i)) := by
    have hc := series_cont θ i
    unfold Function.uncurry rowMass sourceW pointW sourceShape gauss
    fun_prop
  unfold fitted0 density0 moment0
  apply Measurable.div
  · refine Finset.measurable_sum _ fun i _ => measurable_reference ?_
    exact (hr i).mul ((series_cont θ i).comp continuous_snd)
  · exact Finset.measurable_sum _ fun i _ => measurable_reference (hr i)

theorem measurable_grid (θ : ℝ) : Measurable (gridFit θ) := by
  unfold gridFit gridDensity singleDensity gauss
  fun_prop

theorem response_real (h : ℝ → ℝ) (x u : ℝ) :
    responseC true h x u = ((rowSlope 0.04 h x u:ℝ):ℂ) ∧
    responseC false h x u = ((rowPrice 0.04 h x u:ℝ):ℂ) := by
  have he (y : ℝ) : integrandC true h u y =
      (((u-h y)*(1+(u-h y)*(y-u)/2)*gauss (y-u):ℝ):ℂ) := by
    rw [integrandC,integrandFactor,if_pos rfl,←Complex.ofReal_sub y u,real_phi]
    push_cast;rfl
  have hp (y : ℝ) : integrandC false h u y = (((u-h y)^2*gauss (y-u):ℝ):ℂ) := by
    rw [integrandC,integrandFactor,if_neg (by decide),←Complex.ofReal_sub y u,real_phi]
    push_cast;rfl
  have him (g : ℝ → ℝ) : (∫ y, (g y:ℂ)) = ((∫ y, g y : ℝ):ℂ) := integral_ofReal
  unfold responseC
  simp only [he,hp,him,rowSlope,rowPrice,Bool.false_eq_true,if_false,if_true]
  norm_num

def rowG (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  rowSlope 0.04 h (pointW (phaseCut θ) i x) (cellSeries θ i x)

theorem real_G (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (x : ℝ) :
    functionRow true h θ i x = ((rowG h θ i x:ℝ):ℂ) := by
  have he : complexNode (phaseCut θ) i x = ((pointW (phaseCut θ) i x:ℝ):ℂ) := by
    simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
  rw [functionRow,profile_extension,he]
  exact (response_real h _ _).1

end Wits.Gaussian.V13.FixedPath
