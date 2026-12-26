/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAStageBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem stage_control (hx : x ∈ Icc (-100:ℝ) 0) (j : ℕ) (hj : j ≤ 82) :
    val430 (phaseStage (sf430 (x/1024)) j) ∈ Icc (0:ℝ) 1 ∧
    exactStage (x/1024) j ∈ Icc (0:ℝ) 1 ∧
    |val430 (phaseStage (sf430 (x/1024)) j)-exactStage (x/1024) j| ≤ 3*eps430 := by
  induction j with
  | zero =>
    rw [phaseStage,val430_d,exactStage,sub_self,abs_zero]
    exact ⟨⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,mul_nonneg (by norm_num) eps430_pos.le⟩
  | succ j ih =>
    obtain ⟨hu,hy,hc⟩ := ih (by omega)
    obtain ⟨ha,hx'⟩ := phase_argument hx
    have hr : (1:ℝ) ≤ ((82-j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 82-j by omega)
    have h1 := stage_interval ha hu hr
    have h2 := stage_interval hx' hy hr
    rw [mul_comm (x/1024)] at h2
    obtain ⟨hl,hh⟩ := phase_round (val430 (sf430 (x/1024))*
      val430 (phaseStage (sf430 (x/1024)) j)/((82-j:ℕ):ℝ))
    rw [phaseStage_step _ _ (by omega),exactStage,add_sub_add_left_eq_sub]
    exact ⟨⟨by linarith only [h1.1,hh,eps430_tiny],by linarith only [hl,h1.2]⟩,
      ⟨by linarith only [h2.1],by linarith only [h2.2]⟩,stage_gap ha hy (phase_width _) hc hr⟩

theorem rounded_horner (hx : x ∈ Icc (-100:ℝ) 0) :
    val430 (phaseStage (sf430 (x/1024)) 82) ∈ Icc (0:ℝ) 1 ∧
    |val430 (phaseStage (sf430 (x/1024)) 82)-Real.exp (x/1024)| ≤ 4*eps430 := by
  obtain ⟨hu,_,he⟩ := stage_control hx 82 le_rfl
  rw [phaseStage_exact] at he
  have hf : |partialExp (x/1024) 83-Real.exp (x/1024)| ≤ eps430 := by
    rw [abs_sub_comm,eps430,d430,Nat.cast_pow,Nat.cast_ofNat]
    exact (series_430 hx).2.le
  exact ⟨hu,(abs_sub_le _ (partialExp (x/1024) 83) _).trans
    ((add_le_add he hf).trans (by linarith))⟩

end Wits.Gaussian.V13.FixedPath
