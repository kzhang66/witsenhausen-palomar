/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathResidual

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : Ω → ℝ} {a y M : ℝ}
variable {L : (ℝ × ℝ → ℝ) → ℝ}

def primitive (L : (ℝ × ℝ → ℝ) → ℝ) :=
  -mom L 3 2 + 2*mom L 1 0*mom L 2 2 + 3*mom L 1 2 - mom L 1 0*mom L 0 2 -
    2*mom L 0 1*mom L 1 1 - mom L 1 0*mom L 1 1^2

def flux (μ : Measure Ω) (U V : Ω → ℝ) (a y : ℝ) :=
  mass μ U V a y * primitive (expect μ U V a y)

def splitPart (μ : Measure Ω) (U V : Ω → ℝ) (a y : ℝ) :=
  mass μ U V a y * (triple (expect μ U V a y) pairTest / 2 +
    triple (expect μ U V a y) detTest / 6)

theorem flux_deriv (h : Data μ U V M) (a y : ℝ) :
    HasDerivAt (flux μ U V a) (secondVar μ U V a y - splitPart μ U V a y) y := by
  have d (i j) := normalized_diff h a i j y
  have dc := (((d 3 2).neg.add (((d 1 0).const_mul 2).mul (d 2 2))).add
    ((d 1 2).const_mul 3)).sub ((d 1 0).mul (d 0 2))
  have db := (dc.sub (((d 0 1).const_mul 2).mul (d 1 1))).sub
    ((d 1 0).mul ((d 1 1).pow 2))
  have hf := (mass_diff h a y).mul db
  rw [direct_formula h,splitPart,pairTest_moment (law h a y),detTest_moment (law h a y)]
  simp only [direct,linearD_moment (law h a y),squareD_moment (law h a y)]
  convert hf using 1
  try any_goals (funext _; rfl)
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  simp only [μm,mom_one (law h a y),Nat.reduceSub,Nat.reduceAdd,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  ring

end Wits.Gaussian.V13.FixedPath
