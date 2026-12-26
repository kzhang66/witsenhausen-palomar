/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXValues0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}


theorem orthogonal_data : ∀ k : Fin 46,
    (2*(k.val:ℤ)+1)*legZ k.val k.val*momentZ k.val k.val = (legBase:ℤ) ∧
    (∀ j : Fin k.val, momentZ k.val j.val = 0) := by
  intro k
  apply expand_test
  fin_cases k
  · exact leg_norm_0
  · exact leg_norm_1
  · exact leg_norm_2
  · exact leg_norm_3
  · exact leg_norm_4
  · exact leg_norm_5
  · exact leg_norm_6
  · exact leg_norm_7
  · exact leg_norm_8
  · exact leg_norm_9
  · exact leg_norm_10
  · exact leg_norm_11
  · exact leg_norm_12
  · exact leg_norm_13
  · exact leg_norm_14
  · exact leg_norm_15
  · exact leg_norm_16
  · exact leg_norm_17
  · exact leg_norm_18
  · exact leg_norm_19
  · exact leg_norm_20
  · exact leg_norm_21
  · exact leg_norm_22
  · exact leg_norm_23
  · exact leg_norm_24
  · exact leg_norm_25
  · exact leg_norm_26
  · exact leg_norm_27
  · exact leg_norm_28
  · exact leg_norm_29
  · exact leg_norm_30
  · exact leg_norm_31
  · exact leg_norm_32
  · exact leg_norm_33
  · exact leg_norm_34
  · exact leg_norm_35
  · exact leg_norm_36
  · exact leg_norm_37
  · exact leg_norm_38
  · exact leg_norm_39
  · exact leg_norm_40
  · exact leg_norm_41
  · exact leg_norm_42
  · exact leg_norm_43
  · exact leg_norm_44
  · exact leg_norm_45

end Wits.Gaussian.V13.FixedPath
