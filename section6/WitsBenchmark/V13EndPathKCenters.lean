/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKCurve

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def pinned : ℝ := 3.29462462351828166
def phaseVar (θ : ℝ) := (θ-pinned)/0.004
def phaseCut (θ : ℝ) (i : Fin 14) := arcSeries (arcColumns (initial i)) (phaseVar θ)
def phaseCenter (θ : ℝ) (i : Fin 13) := arcSeries (coeffRow i 0) (phaseVar θ)
def phaseLength (θ : ℝ) (i : Fin 13) := phaseCut θ i.succ - phaseCut θ i.castSucc
def displaced (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 14) := phaseCut θ i + v i

theorem switch_zero (i : Fin 14) : phaseCut pinned i = cutRef i := by
  rw [phaseCut,phaseVar,sub_self,zero_div,series_zero,(switch_file i).1];rfl

theorem center_zero (i : Fin 13) : phaseCenter pinned i = centerRef i := by
  rw [phaseCenter,phaseVar,sub_self,zero_div,series_zero,centerRef]
  have hh : (central (coeffRow i 0):ℝ)+50*arcScale = (centerN i:ℝ) := by
    exact_mod_cast (center_file i).1
  rw [←hh,add_div,mul_div_cancel_right₀ _ arith_scale.ne',add_sub_cancel_right]

variable {θ : ℝ} {v : Fin 14 → ℝ}

theorem normalized_phase (ht : |θ-pinned| ≤ 0.000000035) : |phaseVar θ| ≤ 0.00000875 := by
  rw [phaseVar,abs_div,abs_of_pos (by norm_num : (0:ℝ)<0.004),div_le_iff₀ (by norm_num : (0:ℝ)<0.004)]
  linarith

theorem cut_drift (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 14) :
    |phaseCut θ i-cutRef i| ≤ 0.00000011 := by
  rw [←switch_zero,phaseCut,phaseCut,show phaseVar pinned = 0 by simp [phaseVar]]
  exact arc_drift _ (normalized_phase ht) (switch_file i).2

theorem center_drift (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |phaseCenter θ i-centerRef i| ≤ 0.00000011 := by
  rw [←center_zero,phaseCenter,phaseCenter,show phaseVar pinned = 0 by simp [phaseVar]]
  exact arc_drift _ (normalized_phase ht) (center_file i).2

theorem cut_displacement (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (i : Fin 14) : |displaced θ v i-cutRef i| ≤ 0.00200011 := by
  rw [displaced,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add (cut_drift ht i) (hv i)).trans (by norm_num))

theorem all_switch_tables (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (i : Fin 13) :
    SixBounds (cellMass (displaced θ v)) (separation (phaseCenter pinned)) i := by
  rw [funext center_zero]
  exact arbitrary_switches _ (cut_displacement ht hv) i

end Wits.Gaussian.V13.FixedPath
