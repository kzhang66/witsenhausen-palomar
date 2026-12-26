/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleActual

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def ReferenceCheck := statement (doubled pieces) = referenceAccount
def AnchorCheck := statement cellsD = anchorAccount

theorem reference_link (h : ReferenceCheck) :
    |referenceAccount.total-benchmark| < 1/10^32 := by
  have hr : fixedRef = packedPrice (doubled pieces) := packed_optimal all_reference inner_reference
  have hp : (statement (doubled pieces)).lost < 2/10^40 := by
    rw [show statement (doubled pieces) = referenceAccount from h];exact actual_lost.1.2
  have he := actual_error all_reference inner_reference hp
  rw [show statement (doubled pieces) = referenceAccount from h,← hr] at he
  exact (abs_sub_le _ fixedRef _).trans_lt ((add_lt_add he rounded_benchmark).trans (by norm_num))

theorem anchor_link (h : AnchorCheck) :
    |anchorAccount.total-centralOpt| < 1/10^32 := by
  have hr : fixedAnchor = packedPrice cellsD := packed_optimal all_anchor inner_anchor
  have hp : (statement cellsD).lost < 2/10^40 := by
    rw [show statement cellsD = anchorAccount from h];exact actual_lost.2.2
  have he := actual_error all_anchor inner_anchor hp
  rw [show statement cellsD = anchorAccount from h,← hr] at he
  exact (abs_sub_le _ fixedAnchor _).trans_lt ((add_lt_add he rounded_anchor).trans (by norm_num))

theorem decimal_I (h : ReferenceCheck) :
    0.16692231009554064768261826809 < benchmark ∧
    benchmark < 0.16692231009554064768261826810 := by
  have hh := abs_lt.mp (reference_link h)
  constructor <;> linarith only [hh.1,hh.2,actual_decimals.1,actual_decimals.2.1]

theorem decimal_delta (h : ReferenceCheck) (d : AnchorCheck) :
    4.32112011/10^23 < benchmark-centralOpt ∧ benchmark-centralOpt < 4.32112013/10^23 := by
  have hh := abs_lt.mp (reference_link h)
  have hd := abs_lt.mp (anchor_link d)
  constructor <;> linarith only [hh.1,hh.2,hd.1,hd.2,actual_decimals.2.2.1,actual_decimals.2.2.2]

theorem comparison_upper (h : ReferenceCheck) : classical.optimum < 0.166922310095540647682618269 := by
  linarith only [eq_6_4_left,(decimal_I h).2]

end Wits.Gaussian.Reference.Rule
