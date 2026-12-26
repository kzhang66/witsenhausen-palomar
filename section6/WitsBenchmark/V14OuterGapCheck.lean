/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapRaw

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

def test (g G b : ℕ) := 221 * unit < 1000 * total g G b
instance (g G b : ℕ) : Decidable (test g G b) := by unfold test; infer_instance

theorem part1 : test 420 730 40000 := by decide +kernel
theorem part2 : test 688 775 40000 := by decide +kernel
theorem part3 : test 733 782 40000 := by decide +kernel
theorem part4 : test 420 768 280000 := by decide +kernel
theorem part5 : test 726 817 280000 := by decide +kernel
theorem part6 : test 775 822 280000 := by decide +kernel

theorem total_lower {g G b : ℕ} (h : test g G b) : (0.221:ℝ) < val (total g G b) := by
  have hh : (221:ℝ)*unit < 1000*total g G b := by exact_mod_cast h
  rw [val,lt_div_iff₀ unit_pos]
  linarith only [hh]

end Gap

end Wits.Gaussian.V14.Outer
