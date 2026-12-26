/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleCollect
public import WitsBenchmark.BWSeed15_M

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

def cellsArcI : List Raw.Cell := [c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30]
def atomsArcI : List (List Atom) := [a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30]
def startArcI : List (List Launch) := [s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30]

theorem pieces_Arc : cellsArcI.map (decodeCell (8*10^20)) = cellsD := by
  have he : cellsArcI = arcRows := by decide +kernel
  rw [he,cellsD]
  have hh : decodeCell (8*10^20) = restoreCell := by
    funext c
    simp only [decodeCell,restoreCell,decimal,recover,arcScale]
    norm_num
    intro a _
    norm_num [recover,decimal,arcScale]
  rw [hh]

theorem atoms_Arc : tuples cellsD = atomsArcI := by
  rw [← pieces_Arc,tuples_match (by norm_num),show (8*10^20 : ℤ)=800000000000000000000 by norm_num]
  simp only [tableI,cellsArcI,atomsArcI,List.map_cons,List.map_nil,computed18,computed19,computed20,computed21,computed22,computed23,computed24,computed25,computed26,computed27,computed28,computed29,computed30]

theorem launches_Arc : starts cellsD = startArcI := by
  rw [start_match,atoms_Arc]
  simp only [atomsArcI,startArcI,List.map_cons,List.map_nil,opened18,opened19,opened20,opened21,opened22,opened23,opened24,opened25,opened26,opened27,opened28,opened29,opened30]

end Wits.Gaussian.Reference.Rule
