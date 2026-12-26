/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACHolomorphic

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

variable {A : Type} [TopologicalSpace A] {T S : A → ℂ} {Y X₀ : A → ℝ}

theorem joint_op (hT : Continuous T) (l : ℕ → ℤ) :
    Continuous (fun p => phaseOp l (phaseT (T p))) :=
  (show Continuous (fun z => phaseOp l (phaseT z)) from
    continuous_iff_continuousAt.mpr fun z =>
      (phaseOp_diff (g:=phaseT) l (ph_first z)).continuousAt).comp hT

theorem joint_node (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => diskNode i (T p) (S p)) :=
  (((joint_op hT _).div_const _).mul hs).add (((joint_op hT _).add (joint_op hT _)).div_const _)

theorem joint_signal (hT : Continuous T) (hs : Continuous S) (i : Fin 13) :
    Continuous (fun p => signalDisk i (T p) (S p)) := by
  unfold signalDisk doubleOp
  apply continuous_finsetSum
  intro k _
  have hr : Continuous (fun z => rowT z k.val) := continuous_iff_continuousAt.mpr
    fun z => (first_T k.val z).continuousAt
  exact (joint_op hT _).mul (hr.comp hs)

theorem joint_source (hT : Continuous T) (hx : Continuous X₀) (i : Fin 13) :
    Continuous (fun p => phaseSource i (T p) (X₀ p)) := by
  have hl := joint_op hT (intervalRow i)
  have hn := joint_node hT (Complex.continuous_ofReal.comp hx) i
  unfold phaseSource diskLength
  exact (hl.div_const _).mul (continuous_const.mul
    (Complex.continuous_exp.comp (((hn.pow 2).div_const _).neg)))

theorem joint_kernel (hT : Continuous T) (hy : Continuous Y) (hx : Continuous X₀) (i : Fin 13) :
    Continuous (fun p => phaseKernel i (T p) (Y p) (X₀ p)) := by
  have hs := joint_signal hT (Complex.continuous_ofReal.comp hx) i
  have hu := (Complex.continuous_ofReal.comp hy).sub hs
  exact (joint_source hT hx i).mul (continuous_const.mul
    (Complex.continuous_exp.comp (((hu.pow 2).div_const _).neg)))

end Wits.Gaussian.V13.FixedPath
