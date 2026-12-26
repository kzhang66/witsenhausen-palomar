/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainTests

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

theorem fringe_from (hh : 200 ≤ coord v-coord u) :
    fringe (betweenSet u v) u = fringe (beyondLast u) u := by
  have h1 := surrounding v
  have h2 : coord u ≤ 600 := by unfold coord;omega
  ext i
  simp only [fringe,betweenSet,beyondLast,Finset.mem_filter,Finset.mem_Ioo,Finset.mem_Ioc,abs_le]
  omega

theorem fringe_to (hh : 200 ≤ coord v-coord u) :
    fringe (betweenSet u v) v = fringe (untilFirst v) v := by
  have h1 := surrounding u
  have h2 : -600 ≤ coord v := by unfold coord;omega
  ext i
  simp only [fringe,betweenSet,untilFirst,Finset.mem_filter,Finset.mem_Ioo,Finset.mem_Ico,abs_le]
  omega

theorem all_regular :
    regular (Finset.Icc (-800) 800) = regular Numbers.window := by
  symm
  unfold regular budget
  refine Finset.sum_subset (s₁:=Numbers.window) (s₂:=Finset.Icc (-800:ℤ) 800) ?_ ?_
  · intro i
    simp only [Numbers.window,Finset.mem_Icc]
    omega
  intro i _ hi
  simp [cash,feeMass,pointMass,hi]

theorem long_regular (hh : 200 ≤ coord v-coord u) :
    regular (beyondLast u) + regular (untilFirst v) =
      regular Numbers.window + regular (betweenSet u v) := by
  have h1 := surrounding u
  have h2 := surrounding v
  have h3 := coord_bounds u
  have h4 := coord_bounds v
  have he : beyondLast u ∪ untilFirst v=Finset.Icc (-800) 800 := by
    ext i
    simp only [beyondLast,untilFirst,Finset.mem_union,Finset.mem_Ioc,Finset.mem_Ico,Finset.mem_Icc]
    omega
  have hi : beyondLast u ∩ untilFirst v=betweenSet u v := by
    ext i
    simp only [beyondLast,untilFirst,betweenSet,Finset.mem_inter,Finset.mem_Ioc,Finset.mem_Ico,
      Finset.mem_Ioo]
    omega
  rw [← all_regular,← he,← hi]
  unfold regular budget
  symm;exact Finset.sum_union_inter

theorem long_separable (hh : 200 ≤ coord v-coord u) :
    longFee u v = tailCost (beyondLast u) u + tailCost (untilFirst v) v -
      regular Numbers.window := by
  rw [long_identity hh,adjustment,adjustment,fringe_from hh,fringe_to hh,
    rebate (beyondLast u) u,rebate (untilFirst v) v]
  linarith only [long_regular hh]

end Wits.Gaussian.Local.Chain
