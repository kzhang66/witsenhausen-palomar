/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCollect
public import WitsBenchmark.PracRuleWritten0
public import WitsBenchmark.PracRuleWritten6
public import WitsBenchmark.PracRuleWritten12

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw
set_option maxRecDepth 25000
set_option maxHeartbeats 8000000

def cellsRefI : List Raw.Cell := [c00,c01,c02,c03,c04,c05,c06,c07,c08,c09,c10,c11,c12,c13,c14,c15,c16,c17]
def atomsRefI : List (List Atom) := [a00,a01,a02,a03,a04,a05,a06,a07,a08,a09,a10,a11,a12,a13,a14,a15,a16,a17]
def startRefI : List (List Launch) := [s00,s01,s02,s03,s04,s05,s06,s07,s08,s09,s10,s11,s12,s13,s14,s15,s16,s17]

theorem pieces_Ref : cellsRefI.map (decodeCell (10^80)) = (doubled pieces) := by
  simp only [cellsRefI,List.map_cons,List.map_nil,original00,original01,original02,original03,original04,original05,original06,original07,original08,original09,original10,original11,original12,original13,original14,original15,original16,original17]
  rfl

theorem atoms_Ref : tuples (doubled pieces) = atomsRefI := by
  rw [← pieces_Ref,tuples_match (by norm_num),show (10^80 : ℤ)=100000000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num]
  simp only [tableI,cellsRefI,atomsRefI,List.map_cons,List.map_nil,computed00,computed01,computed02,computed03,computed04,computed05,computed06,computed07,computed08,computed09,computed10,computed11,computed12,computed13,computed14,computed15,computed16,computed17]

theorem launches_Ref : starts (doubled pieces) = startRefI := by
  rw [start_match,atoms_Ref]
  simp only [atomsRefI,startRefI,List.map_cons,List.map_nil,opened00,opened01,opened02,opened03,opened04,opened05,opened06,opened07,opened08,opened09,opened10,opened11,opened12,opened13,opened14,opened15,opened16,opened17]

end Wits.Gaussian.Reference.Rule
