/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftTests
public import WitsBenchmark.V14OuterGapLiftExp_M
public import WitsBenchmark.V14OuterGapLiftP1005_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift
theorem checkSeparation {d : ℝ} {m : ℝ → ℝ} (hd : d ∈ Icc (1:ℝ) 3.5)
    (hc : Continuous m) (hm : ∀ x, Envelope (d+x) (m x)) :
    0.22+0.04*d*(12.8-d)+0.0643 < ∫ x in (-5:ℝ)..5, weight d m x := by
  suffices h : passing 0 d m by norm_num [passing,q] at h ⊢;exact h
  by_cases h0 : d ≤ 1.002
  · apply approved (by decide) (by decide) _ hc hm cert1000
    constructor <;> norm_num [q] <;> linarith only [hd.1,h0]
  by_cases h1 : d ≤ 1.005
  · apply approved (by decide) (by decide) _ hc hm cert1002
    constructor <;> norm_num [q] <;> linarith only [h0,h1]
  by_cases h2 : d ≤ 1.01
  · apply approved (by decide) (by decide) _ hc hm cert1005
    constructor <;> norm_num [q] <;> linarith only [h1,h2]
  by_cases h3 : d ≤ 1.02
  · apply approved (by decide) (by decide) _ hc hm cert1010
    constructor <;> norm_num [q] <;> linarith only [h2,h3]
  by_cases h4 : d ≤ 1.04
  · apply approved (by decide) (by decide) _ hc hm cert1020
    constructor <;> norm_num [q] <;> linarith only [h3,h4]
  by_cases h5 : d ≤ 1.08
  · apply approved (by decide) (by decide) _ hc hm cert1040
    constructor <;> norm_num [q] <;> linarith only [h4,h5]
  by_cases h6 : d ≤ 1.16
  · apply approved (by decide) (by decide) _ hc hm cert1080
    constructor <;> norm_num [q] <;> linarith only [h5,h6]
  by_cases h7 : d ≤ 1.32
  · apply approved (by decide) (by decide) _ hc hm cert1160
    constructor <;> norm_num [q] <;> linarith only [h6,h7]
  by_cases h8 : d ≤ 1.64
  · apply approved (by decide) (by decide) _ hc hm cert1320
    constructor <;> norm_num [q] <;> linarith only [h7,h8]
  by_cases h9 : d ≤ 2.2
  · apply approved (by decide) (by decide) _ hc hm cert1640
    constructor <;> norm_num [q] <;> linarith only [h8,h9]
  by_cases h10 : d ≤ 3
  · apply approved (by decide) (by decide) _ hc hm cert2200
    constructor <;> norm_num [q] <;> linarith only [h9,h10]
  apply approved (by decide) (by decide) _ hc hm cert3000
  constructor <;> norm_num [q] <;> linarith only [h10,hd.2]

end Lift
end Gap

end Wits.Gaussian.V14.Outer
