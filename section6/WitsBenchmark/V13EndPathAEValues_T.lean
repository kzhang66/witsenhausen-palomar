/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathAEData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {j : Fin 48} {k : Fin 12} {w : ℤ} {a : Fin 7 → ℤ}

def phaseLine (i : Fin 13) (j : Fin 48) := (phaseRows7 i).getD j.val []
def phaseEdge (k : Fin 12) := phaseEdges7.getD k.val []
def endRow := phaseEdges7.getD 12 []
def lineMass (l : List ℤ) := l.getD 0 0
def lineValues (l : List ℤ) (n : Fin 7) := l.getD (n.val+1) 0

end Wits.Gaussian.V13.FixedPath
