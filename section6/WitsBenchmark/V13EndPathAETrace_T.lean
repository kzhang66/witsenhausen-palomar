/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathAEValues_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


structure ArchiveTrace : Prop where
  bodyM : ∀ i j, weight430 pinned i j = lineMass (phaseLine i j)
  edgeM : ∀ k, source430 (seam pinned k) = lineMass (phaseEdge k)
  lastM : source430 (phaseCut pinned 13) = lineMass endRow
  G : ∀ i j n, g430 (sweep (sample7 n)) i j = lineValues (phaseLine i j) n
  D : ∀ k n, jump430 (sweep (sample7 n)) k = lineValues (phaseEdge k) n
  F : ∀ n, force430 (sweep (sample7 n)) = lineValues endRow n

theorem tabulate_phase (g : ℝ → ℤ) :
    phaseSamples g = (fun n => val430 (g (sweep (sample7 n)))) := rfl





end Wits.Gaussian.V13.FixedPath
