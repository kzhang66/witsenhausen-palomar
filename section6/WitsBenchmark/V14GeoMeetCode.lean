/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSlim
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

def centerNat (D n : ℕ) := max (D+20*n-490) (490-(D+20*n))

def tightMeet (T A B : ℕ) := natDown (A*T*B) (1000000000*A + T*B)

def meetCode (D T n : ℕ) :=
  tightMeet T (slim (centerNat D n)) (slim (centerNat D (49-n)))

def overlapCode (D T : ℕ) :=
  natDown ((95960000-D*D)*serial (meetCode D T) 50) 960000000

end Wits.Gaussian.V14.Geo
