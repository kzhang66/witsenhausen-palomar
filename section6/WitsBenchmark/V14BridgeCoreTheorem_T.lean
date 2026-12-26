/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeCoreEnter
public import WitsBenchmark.V13EndPathAETrace_T

@[expose] public section

/- The main localization implication for v14. The inputs named below
   are hypotheses. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath Remote Allocation SplitTotals
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000
variable {θ a d : ℝ} {v : Fin 14 → ℝ} {T S h : ℝ → ℝ}



structure Witness (T : ℝ → ℝ) (θ : ℝ) (v : Fin 14 → ℝ) : Prop where
  enter : ∃ a d, Entry T θ v a d
  nodes : allInclusions θ v
  first : radius T θ v ≤ 4.276e-11 → TwoPass.comparisons T row1
  second : radius T θ v ≤ 3.263e-12 → TwoPass.comparisons T row2



def Global :=
  ∀ U ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (U =ᵐ[classical.source] T ∨ U =ᵐ[classical.source] flipLaw T) ∧
    ∃ θ v, Witness T θ v



end Wits.Gaussian.V14.Inward.Reach
