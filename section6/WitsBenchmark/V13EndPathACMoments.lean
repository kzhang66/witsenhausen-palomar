/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACJoint

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

open Metric
variable {f : ℂ → ℝ → ℂ} {R M : ℝ}

theorem phase_blend_cont {A : Type} [TopologicalSpace A] {g : A → ℝ → ℂ}
    (d : Bool) (h : Continuous (Function.uncurry g)) :
    Continuous (fun p => phaseBlend d (g p)) := by
  cases d
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h (-1) 1
  simp only [phaseBlend,if_true]
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (h.comp (continuous_id.prodMk (continuous_const (y:=ruleNode j))))

theorem phase_den_cont (d : Bool) : Continuous (Function.uncurry (phaseDen d)) := by
  unfold Function.uncurry phaseDen
  refine continuous_finsetSum _ fun i _ => phase_blend_cont (g:=fun p : ℂ × ℝ =>
    phaseKernel i p.1 p.2) d ?_
  exact joint_kernel (continuous_fst.fst) (continuous_fst.snd) continuous_snd i

theorem phase_num_cont (d : Bool) : Continuous (Function.uncurry (phaseNum d)) := by
  unfold Function.uncurry phaseNum
  refine continuous_finsetSum _ fun i _ => phase_blend_cont (g:=fun (p : ℂ × ℝ) x =>
    phaseKernel i p.1 p.2 x * signalDisk i p.1 x) d ?_
  exact (joint_kernel continuous_fst.fst continuous_fst.snd continuous_snd i).mul
    (joint_signal continuous_fst.fst (Complex.continuous_ofReal.comp continuous_snd) i)

theorem phase_kernel_diff (i : Fin 13) (τ : ℂ) (x y : ℝ) :
    DifferentiableAt ℂ (fun t => phaseKernel i t y x) τ := by
  have hs := (signal_calculus i τ x).1.differentiableAt
  have hn := (disk_derivatives i τ x).2.2.1.differentiableAt
  have hl := (disk_derivatives i τ x).1.differentiableAt
  unfold phaseKernel phaseSource complexPhi
  exact ((hl.div_const _).mul (differentiableAt_const _ |>.mul
    (((hn.pow 2).div_const _).neg.cexp))).mul
      ((differentiableAt_const _).mul
        (((((differentiableAt_const _).sub hs).pow 2).div_const _).neg.cexp))

end Wits.Gaussian.V13.FixedPath
