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
theorem checkConvex {d : ℝ} {m : ℝ → ℝ} (hd : d ∈ Icc (0:ℝ) 0.5)
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) :
    (∫ x in (-5:ℝ)..5, charge true 2.8 d x (m x)) + 0.11*2.8 + 0.0001 < 1-0.13413 := by
  suffices h : passing 2800 d m by norm_num [passing,q] at h ⊢;exact h
  by_cases h0 : d ≤ 0.1
  · apply approved (by decide) (by decide) _ hc hm cert0
    constructor <;> norm_num [q] <;> linarith only [hd.1,h0]
  by_cases h1 : d ≤ 0.2
  · apply approved (by decide) (by decide) _ hc hm cert100
    constructor <;> norm_num [q] <;> linarith only [h0,h1]
  by_cases h2 : d ≤ 0.3
  · apply approved (by decide) (by decide) _ hc hm cert200
    constructor <;> norm_num [q] <;> linarith only [h1,h2]
  by_cases h3 : d ≤ 0.4
  · apply approved (by decide) (by decide) _ hc hm cert300
    constructor <;> norm_num [q] <;> linarith only [h2,h3]
  apply approved (by decide) (by decide) _ hc hm cert400
  constructor <;> norm_num [q] <;> linarith only [h3,hd.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
