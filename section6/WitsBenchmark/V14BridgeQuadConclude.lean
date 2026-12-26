/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeQuadSum
public import WitsBenchmark.V14BridgeQuadTests0
public import WitsBenchmark.V14BridgeQuadExpo_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 250000000
variable {s : Bool} {x y : ℝ}
theorem conc (s : Bool) : valid s = true ∧ ∀ j, total s j ≤ 0 := by
  cases s
  · refine ⟨ok0,?_⟩
    intro j
    cases j
    · exact check0_lo
    · exact check0_hi
    · exact check0_sq
    · exact bound_first
    · exact check0_g
    · exact (show total false .n' ≤ 0 by decide +kernel)
    · exact (show total false .g' ≤ 0 by decide +kernel)
  refine ⟨ok1,?_⟩
  intro j
  cases j
  · exact check1_lo
  · exact check1_hi
  · exact check1_sq
  · exact check1_n
  · exact check1_g
  · exact check1_n'
  exact check1_g'

theorem integral_nonpos (hx : x ∈ Icc (grid (L s)) (grid (A s)))
    (hy : y ∈ Icc (grid (B s)) (grid (R s))) (j : Col) :
    (∫ t in Ioc x y, excess s j t) ≤ 0 := by
  have he := (sum_bound x y hx hy (conc s).1 j).trans (Int.cast_nonpos.mpr ((conc s).2 j))
  rw [sumOn,integral_const_mul] at he
  apply le_of_mul_le_mul_left _ spos
  rw [mul_zero]
  exact nonpos_of_mul_nonpos_left he (by norm_num)
end Wits.Gaussian.V14.CheckedQuad
