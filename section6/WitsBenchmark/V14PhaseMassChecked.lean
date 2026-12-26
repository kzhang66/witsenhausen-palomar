/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

theorem seamM : ∀ k, source430 (seam pinned k) = lineMass (phaseEdge k) := by
  simp only [seam, edge_eq]
  decide +kernel

theorem tailM : source430 (phaseCut pinned 13) = lineMass endRow := by
  rw [edge_eq]
  decide +kernel

private theorem massRow0 : ∀ j, weightZ 0 j = lineMass (phaseLine 0 j) := by decide +kernel
private theorem massRow1 : ∀ j, weightZ 1 j = lineMass (phaseLine 1 j) := by decide +kernel
private theorem massRow2 : ∀ j, weightZ 2 j = lineMass (phaseLine 2 j) := by decide +kernel
private theorem massRow3 : ∀ j, weightZ 3 j = lineMass (phaseLine 3 j) := by decide +kernel
private theorem massRow4 : ∀ j, weightZ 4 j = lineMass (phaseLine 4 j) := by decide +kernel
private theorem massRow5 : ∀ j, weightZ 5 j = lineMass (phaseLine 5 j) := by decide +kernel
private theorem massRow6 : ∀ j, weightZ 6 j = lineMass (phaseLine 6 j) := by decide +kernel
private theorem massRow7 : ∀ j, weightZ 7 j = lineMass (phaseLine 7 j) := by decide +kernel
private theorem massRow8 : ∀ j, weightZ 8 j = lineMass (phaseLine 8 j) := by decide +kernel
private theorem massRow9 : ∀ j, weightZ 9 j = lineMass (phaseLine 9 j) := by decide +kernel
private theorem massRow10 : ∀ j, weightZ 10 j = lineMass (phaseLine 10 j) := by decide +kernel
private theorem massRow11 : ∀ j, weightZ 11 j = lineMass (phaseLine 11 j) := by decide +kernel
private theorem massRow12 : ∀ j, weightZ 12 j = lineMass (phaseLine 12 j) := by decide +kernel
theorem panelM : ∀ i j, weight430 pinned i j = lineMass (phaseLine i j) := by
  simp only [weight_eq]
  intro i
  fin_cases i
  · exact massRow0
  · exact massRow1
  · exact massRow2
  · exact massRow3
  · exact massRow4
  · exact massRow5
  · exact massRow6
  · exact massRow7
  · exact massRow8
  · exact massRow9
  · exact massRow10
  · exact massRow11
  · exact massRow12

structure PhaseSamplesMatch : Prop where
  G : ∀ i j n, g430 (sweep (sample7 n)) i j = lineValues (phaseLine i j) n
  D : ∀ k n, jump430 (sweep (sample7 n)) k = lineValues (phaseEdge k) n
  F : ∀ n, force430 (sweep (sample7 n)) = lineValues endRow n

theorem match_iff : ArchiveTrace ↔ PhaseSamplesMatch :=
  ⟨fun h => ⟨h.G,h.D,h.F⟩,fun h => ⟨panelM,seamM,tailM,h.G,h.D,h.F⟩⟩

end Wits.Gaussian.V14.Phase
