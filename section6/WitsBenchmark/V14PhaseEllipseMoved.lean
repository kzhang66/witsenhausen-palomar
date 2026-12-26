/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipseIntegral_M
public import WitsBenchmark.V14PhaseEllipseError
public import WitsBenchmark.V13EndPathWGaussian_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11
namespace Ellipse

theorem rule_checked : Rule ruleNode ruleCoeff :=
  ⟨fun j => (nodes_checked j).2.le,weights_norm,rule_moments⟩

/-- V14, line 7192. Source integrands are analytic through the ellipse.
Only the boundary of the parameter-six ellipse needs a size bound. -/
theorem moved_quadrature {F : ℂ → ℂ} {B : ℝ}
    (hf : DifferentiableOn ℂ F (Metric.closedBall 0 3.5))
    (hb : ∀ t, ‖F (jouk (circle6 t))‖ ≤ B) (hB : 0 < B) :
    |discreteW (fun z => (F z).re) - referenceW (fun z => (F z).re)| < B/10^73 :=
  rule_error rule_checked hf hb hB

def localCoordinate (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  back (phaseCut θ i.castSucc) (phaseCut θ i.succ) (complexNode (displaced θ v) i z)

def signal (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  signalDisk i θ (localCoordinate θ v i z) + (lifted v i:ℂ)

variable {θ : ℝ} {v : Fin 14 → ℝ}

theorem real_signal (i : Fin 13) (x : ℝ) :
    signal θ v i x = (raised θ v i (pointW (displaced θ v) i x):ℂ) := by
  have h : localCoordinate θ v i x =
      (localZ θ i (pointW (displaced θ v) i x):ℂ) := by
    unfold localCoordinate back localZ phaseLength complexNode pointW
    push_cast
    rfl
  rw [signal,h,profile_extension,raised,realSignal,Complex.ofReal_add]

theorem mapped_span (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) : spanW (displaced θ v) i < 9.044 := by
  have hl := (lengths ht i).2
  unfold phaseLength at hl
  unfold spanW displaced
  linarith only [hl,(abs_le.mp (hv i.castSucc)).1,(abs_le.mp (hv i.succ)).2]

theorem mapped_geometry (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (t : ℝ) :
    ‖localCoordinate θ v i (jouk (circle6 t))‖ < 3.10 ∧
    ‖signal θ v i (jouk (circle6 t))-(phaseCenter θ i:ℂ)‖ < 1.81 ∧
    |(complexNode (displaced θ v) i (jouk (circle6 t))).im| < 13.3 ∧
    displaced θ v i.castSucc - 9.5 <
      (complexNode (displaced θ v) i (jouk (circle6 t))).re ∧
    (complexNode (displaced θ v) i (jouk (circle6 t))).re <
      displaced θ v i.succ + 9.5 := by
  have hz : ‖localCoordinate θ v i (jouk (circle6 t))‖ < 3.10 :=
    back_radius (a:=phaseCut θ i.castSucc) (b:=phaseCut θ i.succ) (lengths ht i).1
      (hv i.castSucc) (hv i.succ) t
  refine ⟨hz,?_,affine_bounds (proper_interval ht hv i) (mapped_span ht hv i) t⟩
  have hh := (analytic_cell (disk_real (ht.trans (by norm_num))) (hz.le.trans (by norm_num)) i).1
  rw [indexU,original_extension] at hh
  change ‖signalDisk i θ (localCoordinate θ v i (jouk (circle6 t)))-(phaseCenter θ i:ℂ)‖ < 1.8 at hh
  rw [signal,add_sub_right_comm]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hh,lift_size hv i]

end Ellipse

end Wits.Gaussian.V14.Phase
