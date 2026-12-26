/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADPhysical_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

variable {A : Type} [TopologicalSpace A] {T X Y : A → ℝ}

theorem argX_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argX (T p) i (X p)) := by
  have hu := Complex.continuous_re.comp
    (joint_node (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)
  simpa only [Function.comp_def,diskNode_real,Complex.ofReal_re,argX] using hu

theorem argU_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => cellSeries (T p) i (X p)) := by
  have hu := Complex.continuous_re.comp
    (joint_signal (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)
  simpa only [Function.comp_def,profile_extension,Complex.ofReal_re] using hu

theorem argD_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argD (T p) i (X p)) :=
  Complex.continuous_re.comp
    (joint_velocity (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)

theorem argV_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argV (T p) i (X p)) :=
  Complex.continuous_re.comp
    (joint_nodeRate (Complex.continuous_ofReal.comp ht) (Complex.continuous_ofReal.comp hx) i)

theorem argLen_cont (ht : Continuous T) (i : Fin 13) :
    Continuous (fun p => phaseLength (T p) i) :=
  (continuous_iff_continuousAt.mpr fun θ => (argL_diff θ i).continuousAt).comp ht

theorem argL_cont (ht : Continuous T) (i : Fin 13) :
    Continuous (fun p => argL (T p) i) :=
  Complex.continuous_re.comp (joint_rate (Complex.continuous_ofReal.comp ht) (intervalRow i))

theorem argW_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => argW (T p) i (X p)) :=
  ((argLen_cont ht i).div_const _).mul (sourcePdf_cont.comp (argX_cont ht hx i))

theorem rateW_cont (ht : Continuous T) (hx : Continuous X) (i : Fin 13) :
    Continuous (fun p => rateW (T p) i (X p)) := by
  have hl := argLen_cont ht i
  have ha := argL_cont ht i
  have hv := argV_cont ht hx i
  have hn := argX_cont ht hx i
  have hp : Continuous (fun p => sourcePdf (argX (T p) i (X p))) := sourcePdf_cont.comp hn
  unfold rateW
  fun_prop

end Wits.Gaussian.V13.FixedPath
