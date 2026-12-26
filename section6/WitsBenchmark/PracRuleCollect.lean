/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleRawSeed

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
def tuples (cs : List Piece) := cs.map (fun c => nodes.map (atomR c))
def starts (cs : List Piece) := (tuples cs).map (List.map launchR)
def tableI (D : ℤ) (cells : List Raw.Cell) := cells.map (fun c => samples.map (atomI D c))

theorem tuples_match {D : ℤ} (hd : 0 < D) (l : List Raw.Cell) :
    tuples (l.map (decodeCell D)) = tableI D l := by
  unfold tuples tableI
  rw [List.map_map]
  exact List.map_congr_left fun c _ => (coded_list hd c).symm

theorem start_match (cs : List Piece) : starts cs = (tuples cs).map (List.map launch) := by
  unfold starts
  rw [show launchR = launch from funext fun p => (launch_exact p).symm]

end Wits.Gaussian.Reference.Rule
