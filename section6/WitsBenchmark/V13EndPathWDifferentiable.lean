/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWDominate
public import WitsBenchmark.V13EndPathWComplexRows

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

theorem analytic_response (force : Bool) (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45) :
    Differentiable ℂ (fun w => ∫ y, integrandC force h w y) := by
  intro z
  let R := ‖z‖+1
  have hi (a : ℂ) : AEStronglyMeasurable (integrandC force h a) volume := by
    apply Measurable.aestronglyMeasurable
    unfold integrandC
    cases force <;> simp only [integrandFactor,complexPhi,Bool.false_eq_true,
      if_false,if_true] <;> fun_prop
  have hd (a : ℂ) : AEStronglyMeasurable (primeIntegrand force h a) volume := by
    apply Measurable.aestronglyMeasurable
    unfold primeIntegrand
    cases force <;> simp only [integrandFactor,primeFactor,complexPhi,
      Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hz : ‖z‖ ≤ R := by unfold R;linarith
  have he (v : ℂ) (hv : v ∈ Metric.ball z 1) : ‖v‖ ≤ R := by
    rw [Metric.mem_ball,dist_eq_norm] at hv
    have hw := norm_add_le (v-z) z
    rw [sub_add_cancel] at hw
    unfold R;linarith
  have hc := circleCap_int R
  have ha := hc.mono' (hi z) (ae_of_all _ fun y => (local_cap force (hh y) hz).1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (F:=integrandC force h) (F':=primeIntegrand force h) (x₀:=z) (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ)<1))
    (Eventually.of_forall hi) ha (hd z)
    (ae_of_all _ fun y v hv => (local_cap force (hh y) (he v hv)).2) hc
    (ae_of_all _ fun y v _ => prime_identity force h v y)).2.differentiableAt

def functionRow (force : Bool) (h : ℝ → ℝ) (θ : ℝ) (i : Fin 13) (z : ℂ) :=
  responseC force h (complexNode (phaseCut θ) i z) (signalDisk i θ z)

theorem function_row_diff (force : Bool) (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (θ : ℝ) (i : Fin 13) :
    Differentiable ℂ (functionRow force h θ i) := by
  have hs : Differentiable ℂ (signalDisk i θ) :=
    fun z => (signal_calculus i θ z).2.2.1.differentiableAt
  have hn : Differentiable ℂ (complexNode (phaseCut θ) i) := by
    unfold complexNode;fun_prop
  unfold functionRow responseC
  apply Differentiable.add
  · cases force <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  · exact (analytic_response force hm hh).comp hs

end Wits.Gaussian.V13.FixedPath
