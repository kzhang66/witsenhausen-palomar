/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhaseEllipsePaddedSeams
public import WitsBenchmark.V14PhaseWeights64
public import WitsBenchmark.V13EndPathYComparison_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
open Parameters

open V13.FixedPath

open V11 V13.Flow
namespace Ellipse

variable {θ x a : ℝ} {v : Fin 14 → ℝ}

/-- Finite 125-mesh inequalities, without any integrals or derivatives of
observation functions. The terms at source nodes and cuts include explicit
allowances for the analysis above. -/
structure GridEnclosures (θ : ℝ) (v w : Fin 14 → ℝ) : Prop where
  gradient : ∀ k l, nodeForm barMass (rawUpper θ v w) k l ≤ valueMat (get11 outerN) k l
  cross : ∀ k l, valueMat (get11 crossLo) k l ≤ rawCross θ v w k l-crossPad θ v k l ∧
    rawCross θ v w k l + crossPad θ v k l ≤ valueMat (get11 crossHi) k l

theorem padded_inclusion (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (h₇ : v 7 = 0) (hx : x ∈ Icc (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) x)
    (hh : GridEnclosures θ (along v x) (along v a)) :
    Nonempty (NodeInclusion θ v x a) := by
  have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1,ha.2.trans hx.2⟩
  have hhx := along_small hv hx
  have hha := along_small hv ha'
  let V := along v x
  let W := along v a
  refine ⟨{ wt := weights θ V
            g := exactNodes θ V W
            γ := rawUpper θ V W
            trueGram := bodyMatrix θ V W true
            trueCross := fun k l => bodyMatrix θ V W false k l + seamMatrix θ V W k l
            sampled := fun k l => sampleMatrix θ V W false k l + seamMatrix θ V W k l
            weights_lo := fun i j => (moved_node_cap ht hhx i j).1.le
            weights_hi := fun i j => (moved_node_cap ht hhx i j).2
            node_upper := raw_node_upper ht hhx hha
            sum_upper := hh.gradient
            cross_interval := ?_
            energy := response_identity ht hv h₇ ha' x
            cross := cross_identity ht hv h₇ ha' x
            errorGram := contribution_pad ht hhx hha true
            errorCross := ?_ }⟩
  · intro k l
    obtain ⟨hl,hu⟩ := hh.cross k l
    obtain ⟨h₁,h₂⟩ := abs_le.mp (cross_padding ht hhx hha k l)
    dsimp only [V,W]
    constructor <;> linarith only [hl,hu,h₁,h₂]
  intro k l
  rw [add_sub_add_right_eq_sub]
  exact contribution_pad ht hhx hha false k l

theorem all_inclusions_of_grid (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0)
    (hh : ∀ x ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) x,
      GridEnclosures θ (along v x) (along v a)) : allInclusions θ v :=
  fun x hx a ha => padded_inclusion ht hv h₇ hx ha (hh x hx a ha)

end Ellipse

end Wits.Gaussian.V14.Phase
