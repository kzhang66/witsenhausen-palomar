/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoExtraBook
public import WitsBenchmark.V14GeoBoxEffort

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

def lowSlice (L U n : ℕ) :=
  natUp ((U+1242)*(U+1242)*sheetUp (lowNoise L U (sight n))) 4000000

def highSlice (U Q A : ℕ) :=
  natUp ((U+1242)*(U+1242)*A) (4000000*Q)

def innerSlice (L U Q W : ℕ) :=
  serial (fun n => boxBill L U (sight (n+60)) Q (wordAt W (n+60))) 350

def chargeSlice (L U Q W : ℕ) :=
  5*serial (fun n => lowSlice L U (5*n+4)) 12 +
  innerSlice L U Q W +
  10*serial (fun n => highSlice U Q (wordAt W (410+10*n))) 30 +
  540*highSlice U Q (wordAt W 710) +
  80000*(bellUpper (50*(L-3000))+bellUpper (50*(28000-U)))

def billSlice (i j I J : ℕ) :=
  chargeSlice (signalN i j) (signalN I J) (qLower40 (r40 I (stretch J)))
    (packedFee oldBand extraBook I (stretch J))

def wholeSlice (i j I J : ℕ) := boxStage i j I J + billSlice i j I J

end Wits.Gaussian.V14.Geo
