/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingHDef
public import WitsBenchmark.V14SavingRounded
public import WitsBenchmark.V14SavingHarm

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

def payment (w : ℕ) : ℝ := (w:ℝ)/10^18

theorem int_harm (a b w : ℕ) :
    readQ (scaledH a b w) ≤ harm (readQ a) (payment w*readQ b) := by
  by_cases ha : a=0
  · simp [ha,scaledH,readQ,harm]
  have hd : 0 < a*10^18+w*b := by positivity
  refine (floor_down _ _ hd).trans ?_
  unfold harm readQ payment
  push_cast
  have hq := qpos
  have hd' : 0 < (a:ℝ)*10^18+w*(b:ℝ) := by positivity
  have hsum : 0 < (a:ℝ)/Q + (w:ℝ)/10^18 * ((b:ℝ)/Q) := by positivity
  apply le_of_eq
  field_simp
  ring

theorem all_pos (v : ℝ) (w i : ℕ) : 0 ≤ short v (payment w) i := by
  have hh := low_pos 0 (tick i) (tick (i+1))
  have hh' := low_pos v (tick i) (tick (i+1))
  unfold short harm payment
  positivity

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
