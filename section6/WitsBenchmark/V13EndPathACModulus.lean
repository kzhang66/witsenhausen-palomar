/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACMajor_M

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

theorem cRow_bound (ht : phaseOk τ) (hx : |x| ≤ 1) (d q : Bool) (i : Fin 13) :
    ‖cRow d q i τ x‖ < 81000 := by
  obtain ⟨hn,_,hs,_⟩ := phase_node_bounds ht hx i
  let w := signalDisk i τ x-diskNode i τ x
  have hw : ‖w‖ ≤ 95 := (norm_sub_le _ _).trans ((add_le_add hs hn).trans (by norm_num))
  have hm : ‖if q then w else w^2‖ ≤ 95^2 := by
    split
    · exact hw.trans (by norm_num)
    · rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hw _
  unfold cRow
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul,show ‖(0.04:ℂ)‖ = (0.04:ℝ) by norm_num]
  exact (add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
    (cPart_integral_bound ht hx d q i)).trans_lt (by norm_num)

theorem cJump_bound (ht : phaseOk τ) (d : Bool) (k : Fin 12) :
    ‖cJump d k τ‖ < 162000 := by
  rw [cJump]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add
    (cRow_bound ht (by norm_num : |(1:ℝ)| ≤ 1) d false k.castSucc)
    (cRow_bound ht (by norm_num : |(-1:ℝ)| ≤ 1) d false k.succ)).trans_le (by norm_num))

end Wits.Gaussian.V13.FixedPath
