/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathACMoments

@[expose] public section

/-! ### V13EndPathACMixing -/
section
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

theorem phase_blend_diff (hc : Continuous (Function.uncurry f))
    (hd : ∀ z x, DifferentiableAt ℂ (fun t => f t x) z) (d : Bool) (τ : ℂ) :
    DifferentiableAt ℂ (fun z => phaseBlend d (f z)) τ := by
  cases d
  · exact phase_diff_integral (f:=f) (a:=-1) (b:=1) (R:=1) (by norm_num) (by norm_num)
      hc.continuousOn fun z _ x _ => hd z x
  simp only [phaseBlend,if_true]
  exact DifferentiableAt.fun_sum fun j _ => (hd τ (ruleNode j)).const_mul _

theorem phase_den_diff (d : Bool) (τ : ℂ) (y : ℝ) :
    DifferentiableAt ℂ (fun z => phaseDen d z y) τ := by
  unfold phaseDen
  refine DifferentiableAt.fun_sum fun i _ =>
    phase_blend_diff (f:=fun z => phaseKernel i z y) ?_ (fun z x => phase_kernel_diff i z x y) d τ
  exact joint_kernel continuous_fst continuous_const continuous_snd i

theorem phase_num_diff (d : Bool) (τ : ℂ) (y : ℝ) :
    DifferentiableAt ℂ (fun z => phaseNum d z y) τ := by
  unfold phaseNum
  refine DifferentiableAt.fun_sum fun i _ => phase_blend_diff
    (f:=fun z x => phaseKernel i z y x * signalDisk i z x) ?_ ?_ d τ
  · exact (joint_kernel continuous_fst continuous_const continuous_snd i).mul
      (joint_signal continuous_fst (Complex.continuous_ofReal.comp continuous_snd) i)
  exact fun z x => (phase_kernel_diff i z x y).mul (signal_calculus i z x).1.differentiableAt

theorem phase_receiver_diff (d : Bool) (hne : phaseDen d τ y ≠ 0) :
    DifferentiableAt ℂ (fun z => phaseReceiver d z y) τ :=
  (phase_num_diff d τ y).div (phase_den_diff d τ y) hne

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathACTube -/
section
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

def regularPhase (d : Bool) (z : ℂ) := ∀ y : ℝ, |y| ≤ 60 → phaseDen d z y ≠ 0

theorem phase_regular (ht : phaseOk τ) (d : Bool) : regularPhase d τ :=
  fun _ hy => (phase_mean_bound ht hy d).1

theorem phase_tube {d : Bool} (ht : regularPhase d τ) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ closedBall τ R, regularPhase d w := by
  let S := {p : ℂ × ℝ | Function.uncurry (phaseDen d) p ≠ 0}
  have ho : IsOpen S := isOpen_ne_fun (phase_den_cont d) continuous_const
  have hsub : {τ} ×ˢ Icc (-60:ℝ) 60 ⊆ S := by
    rintro ⟨t,y⟩ ⟨ht',hy⟩
    change t = τ at ht'
    subst t
    exact ht y (abs_le.mpr hy)
  obtain ⟨u,v,hu,_,h₁,h₂,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho hsub
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds (h₁ (mem_singleton τ)))
  exact ⟨R,hR,fun w hw y hy => hs (a:=(w,y)) ⟨hb hw,h₂ (abs_le.mp hy)⟩⟩

end Wits.Gaussian.V13.FixedPath
end
end
