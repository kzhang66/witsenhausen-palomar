/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareOps
public import WitsBenchmark.V14GeoPackedSource_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem adopt_serial : Bare.serial = serial := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Bare.serial,serial,ih]

end Wits.Gaussian.V14.Geo
