/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.Benchmark

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference

theorem decimal_24 {x : ℝ} (hx : FineInterval x) :
    ⌊x*10^24+1/2⌋ = 166922310095540647682618 ∧
    |x-0.166922310095540647682618| < 5e-25 := by
  rw [Int.floor_eq_iff,abs_lt]
  norm_num
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [hx.1,hx.2]

theorem decimal_24_excess (hi : ReferenceInterval benchmark)
    (hg : benchmark-classical.optimum < 9.82e-26) :
    ⌊classical.optimum*10^24+1/2⌋ = 166922310095540647682618 ∧
    |classical.optimum-0.166922310095540647682618| < 5e-25 :=
  decimal_24 (fine_cost hi eq_6_4_left hg)

end Wits.Gaussian.V14.InlineTransfer
