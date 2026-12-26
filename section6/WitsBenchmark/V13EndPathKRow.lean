/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathKEntry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow


def columnTest (z cap : ℕ) : Prop :=
  ∀ i : Fin 13,
    (∀ j : Fin 13, j ≠ i → halfWidth+2*z*stepN ≤ distN i j ∧
      momentN (distN i j) z < EqualMix.U) ∧
    (∑ j ∈ Finset.univ.erase i, limitN i j z) ≤ cap * 100000

theorem column_sound {m : Fin 13 → ℝ} (hm : boxedMass m) {z cap : ℕ}
    (hc : columnTest z cap) (i : Fin 13) :
    tableRow m (separation centerRef) (abscissa z) i ≤ abscissa cap := by
  have hs : ∑ j ∈ Finset.univ.erase i, (limitN i j z:ℝ) ≤ (cap:ℝ)*100000 := by
    exact_mod_cast (hc i).2
  unfold tableRow
  refine le_trans (Finset.sum_le_sum (fun j hj =>
    major_entry hm i j (Finset.mem_erase.mp hj).1 z ((hc i).1 j (Finset.mem_erase.mp hj).1))) ?_
  rw [←Finset.sum_div,abscissa]
  linarith only [hs]

end Wits.Gaussian.V13.FixedPath
