/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedBand

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

def central : Band :=
  ⟨100,16800307992,154,180,16713461007,16691296098,16687498200,16701041776,6.193,7.222⟩
def extended : Band :=
  ⟨130,16698930006,153,186,16701274394,16684030274,16690099665,16699808326,6.134,7.460⟩
def originBand : Band :=
  ⟨0,17502817649,156,171,16710778405,16677737007,16682951400,16709243032,6.259,6.859⟩

theorem central_valid : Valid central := by
  constructor <;> norm_num [central,goal,ramp,site]

theorem extended_valid : Valid extended := by
  constructor <;> norm_num [extended,goal,ramp,site]

theorem origin_valid : Valid originBand := by
  constructor <;> norm_num [originBand,goal,ramp,site]

theorem central_interpolation :
    ramp central.i central.A central.B central.lo = 667806998283/40 ∧
    ramp central.j central.U central.V central.hi = 83474735834/5 := by
  norm_num [central,ramp,site]

theorem extended_interpolation :
    ramp extended.i extended.A extended.B extended.lo = 16695238952 ∧
    ramp extended.j extended.U extended.V extended.hi = 33389907991/2 := by
  norm_num [extended,ramp,site]

theorem published_rounding :
    ⌊ramp central.i central.A central.B central.lo⌋=16695174957 ∧
    ⌊ramp central.j central.U central.V central.hi⌋=16694947166 ∧
    ⌊ramp extended.i extended.A extended.B extended.lo⌋=16695238952 ∧
    ⌊ramp extended.j extended.U extended.V extended.hi⌋=16694953995 := by
  rw [central_interpolation.1,central_interpolation.2,extended_interpolation.1,extended_interpolation.2]
  norm_num [Int.floor_eq_iff]

end Wits.Gaussian.Local.Marked
