/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZOpBounds_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {z τ : ℂ} {r : ℕ}

theorem analytic_velocity (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    ‖velocityDisk i τ x‖ < 1.39 ∧ ‖accelerationDisk i τ x‖ < 0.02 := by
  obtain ⟨_,hd,hs⟩ := phase_controls ht
  obtain ⟨h₁,h₂,_⟩ := profile_disk_check i
  have hr := real_control hx
  exact ⟨(numerical_limit (norm_doubleOp _ hd hr) h₁).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ hs hr) h₂).trans_le (by norm_num)⟩

theorem analytic_cell (ht : ‖τ-(pinned:ℂ)‖ ≤ 0.004) (hz : ‖z‖ ≤ 3.5) (i : Fin 13) :
    ‖signalDisk i τ z-phaseOp (indexU i 0) (phaseT τ)‖ < 1.8 ∧
    ‖velocityDisk i τ z‖ < 2 ∧ ‖slopeDisk i τ z‖ < 0.5 ∧
    ‖mixedDisk i τ z‖ < 0.3 ∧ ‖curveDisk i τ z‖ < 0.04 := by
  obtain ⟨h₀,hd,_⟩ := phase_controls ht
  obtain ⟨_,_,h₁,h₂,h₃,h₄,h₅⟩ := profile_disk_check i
  have hz₄ : ‖z‖ ≤ (↑(4:ℕ):ℝ) := hz.trans (by norm_num)
  have hb : boundedZ (rowT z) (majT 4) := T_major hz₄
  have hc : boundedZ (rowD z) (majD 4) := D_major hz₄
  have hs : boundedZ (rowS z) (majS 4) := S_major hz₄
  rw [signalDisk,off_constant]
  exact ⟨(numerical_limit (norm_doubleOp _ h₀ (off_control hz)) h₁).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ hd hb) h₂).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ h₀ hc) h₃).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ hd hc) h₄).trans_le (by norm_num),
    (numerical_limit (norm_doubleOp _ h₀ hs) h₅).trans_le (by norm_num)⟩

theorem original_extension (a : List ℤ) (θ : ℝ) :
    phaseOp (atIndex a) (phaseT θ) = (arcSeries a (phaseVar θ):ℂ) := by
  have he : sArg θ = (phaseVar θ:ℂ) := by
    rw [sArg,phaseVar];push_cast;rfl
  unfold phaseOp arcSeries phaseT
  simp only [he,Treal,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_natCast]

theorem profile_extension (i : Fin 13) (θ x : ℝ) :
    signalDisk i θ x = (cellSeries θ i x:ℂ) := by
  simp only [signalDisk,doubleOp,indexU,rowT,Treal,original_extension,cellSeries,
    Complex.ofReal_sum,Complex.ofReal_mul]

end Wits.Gaussian.V13.FixedPath
