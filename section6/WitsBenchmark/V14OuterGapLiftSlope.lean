/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftTests
public import WitsBenchmark.V14OuterGapLiftExp_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift
theorem checkSlope {d : ℝ} {m : ℝ → ℝ} (hd : d ∈ Icc (0.5:ℝ) 1)
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) :
    (∫ x in (-5:ℝ)..5, charge false 0.85 d x (m x)) + 0.11*0.85 + 0.0001 < 1.04*d-0.256-0.0504 := by
  suffices h : passing 850 d m by norm_num [passing,q] at h ⊢;exact h
  by_cases h0 : d ≤ 0.505
  · apply approved (by decide) (by decide) _ hc hm cert500
    constructor <;> norm_num [q] <;> linarith only [hd.1,h0]
  by_cases h1 : d ≤ 0.51
  · apply approved (by decide) (by decide) _ hc hm cert505
    constructor <;> norm_num [q] <;> linarith only [h0,h1]
  by_cases h2 : d ≤ 0.52
  · apply approved (by decide) (by decide) _ hc hm cert510
    constructor <;> norm_num [q] <;> linarith only [h1,h2]
  by_cases h3 : d ≤ 0.54
  · apply approved (by decide) (by decide) _ hc hm cert520
    constructor <;> norm_num [q] <;> linarith only [h2,h3]
  by_cases h4 : d ≤ 0.58
  · apply approved (by decide) (by decide) _ hc hm cert540
    constructor <;> norm_num [q] <;> linarith only [h3,h4]
  by_cases h5 : d ≤ 0.66
  · apply approved (by decide) (by decide) _ hc hm cert580
    constructor <;> norm_num [q] <;> linarith only [h4,h5]
  by_cases h6 : d ≤ 0.8
  · apply approved (by decide) (by decide) _ hc hm cert660
    constructor <;> norm_num [q] <;> linarith only [h5,h6]
  apply approved (by decide) (by decide) _ hc hm cert800
  constructor <;> norm_num [q] <;> linarith only [h6,hd.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
