/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleGlobal
public import WitsBenchmark.PracRuleAtomSum
public import WitsBenchmark.PracRuleValidD

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem optimized_rounded {cs : List Piece} (hs : Checked cs) :
    |optimal (aggregate fixedCell cs) - optimal (aggregate estimate cs)| ≤ roundCap :=
  inf_difference (unrounded_nonnegative hs.2) fun _ hf => all_rounded hs hf

theorem round_cap : roundCap < 1/10^52 := by norm_num [roundCap,unitErr,S]

def fixedRef := optimal (aggregate fixedCell (doubled pieces))
def fixedAnchor := optimal (aggregate fixedCell cellsD)
def centralOpt := optimal (aggregate priceCell cellsD)

theorem rounded_benchmark : |fixedRef-benchmark| < 2/10^40 := by
  have hb : |fixedRef-atomOpt| < 1/10^52 := lt_of_le_of_lt (optimized_rounded all_reference) round_cap
  have hn := abs_sub_le fixedRef atomOpt benchmark
  linarith only [hn,hb,full_source_absolute]

theorem rounded_anchor : |fixedAnchor-centralOpt| < 2/10^40 := by
  unfold fixedAnchor centralOpt
  have hb := lt_of_le_of_lt (optimized_rounded all_anchor) round_cap
  exact lt_of_le_of_lt (abs_sub_le _ (optimal (aggregate estimate cellsD)) _)
    ((add_lt_add hb anchor_quadrature).trans (by norm_num))

theorem upper_from_fixed (h : fixedRef ≤ 0.1669223101) : classical.optimum < 0.166922311 := by
  linarith only [eq_6_4_left,(abs_lt.mp rounded_benchmark).1,h]

end Wits.Gaussian.Reference.Rule
