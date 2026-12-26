/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAdoptCommon
public import WitsBenchmark.V14GeoBareBands
public import WitsBenchmark.V14GeoEntry0422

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

theorem adopt_accum : Bare.accum = TableBound.accum := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Bare.accum,TableBound.accum,ih]

theorem adopt_fact : Bare.fact = Nat.factorial := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [Bare.fact,Nat.factorial_succ,ih]

theorem adopt_digit : Bare.digit = TableBound.digit := by
  funext d x i
  simp only [Bare.digit,TableBound.digit,Bare.root,TableBound.root,Bare.den,
    TableBound.den,adopt_fact]
  all_goals rfl

theorem adopt_box : Bare.boxStage = boxStage := by
  funext i j I J
  simp only [Bare.boxStage,boxStage,Bare.feeR,feeR,Bare.feeL,feeL,
    Bare.up2000,up2000,Bare.low2000,low2000,Bare.rightQ,TableBound.rightQ,
    Bare.leftQ,TableBound.leftQ,Bare.hi,TableBound.hi,Bare.lo,TableBound.lo,
    Bare.top,TableBound.top,Bare.bottom,TableBound.bottom,Bare.even,TableBound.even,
    Bare.odd,TableBound.odd,adopt_digit,adopt_accum]
  all_goals rfl

theorem adopt_packed : Bare.packedFee = packedFee := by
  funext old H i j
  rw [Bare.packedFee,packedFee,adopt_serial]
  rfl

theorem adopt_charge : Bare.chargeSlice = chargeSlice := by
  funext L U Q W
  simp only [Bare.chargeSlice,chargeSlice,Bare.innerSlice,innerSlice,adopt_serial]
  all_goals rfl

theorem adopt_whole : Bare.wholeSlice = wholeSlice := by
  funext i j I J
  simp only [Bare.wholeSlice,wholeSlice,adopt_box,Bare.billSlice,billSlice,
    adopt_charge,adopt_packed]
  all_goals rfl

theorem adopt_entry (i : ℕ) : Bare.entryTest i = entryTest i := by
  simp only [Bare.entryTest,entryTest,adopt_whole]
  all_goals rfl

theorem adopt_earlier : ∀ i < 431, Bare.entryTest i = true := by
  intro i hi
  rw [adopt_entry]
  exact throughEntry431 i hi

end Wits.Gaussian.V14.Geo
