/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeMatrixRays
public import WitsBenchmark.V14BridgeMatrixBudget_T
public import WitsBenchmark.V14BridgeMatrixBoth_T
public import WitsBenchmark.V14BridgeMatchRates
public import WitsBenchmark.V14BridgeMatchCuts
public import WitsBenchmark.V14BridgeCapCheck
public import WitsBenchmark.V14BridgeAreaSum
public import WitsBenchmark.V14BridgeQuadExact

@[expose] public section

/- Isolated 6.1 bridge. Phase.RowsMatch is explicit. No import of V14PhaseVerified. -/

-- Source: V14BridgeCertifiedRows.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Allocation SplitTotals
variable {S : ℝ → ℝ}
end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixPhysical.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof
variable {S : ℝ → ℝ}






end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixCertified.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof SplitTotals
variable {S : ℝ → ℝ}

/-- The two-stage posterior inequalities and the price tests are stated
    separately. The latter have no optimizer in their quantifiers. -/
def grade (r : ℝ) := decide (r ≤ 3.263e-12)





end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixBenchmark.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof
variable {S : ℝ → ℝ}




end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatchPosterior.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Trace Gain MatrixProof Allocation SplitTotals RayProof
open InlineTransfer InlineTransfer.Envelope
open Wits.Gaussian.V14.Inward.Reach.Joint.Match
namespace MomentProof
variable {a d w : ℝ} {i : Bool}

/-- These are fixed, reference-only one-dimensional moment inequalities.
    The variables are endpoints of integration, not an optimal policy. -/
def MomentRows :=
  (∀ x y, x ∈ Icc lo5 hi5 → y ∈ Icc (lo6 false) (hi6 false) →
    Row5 (group (Ioc x y)) arc5) ∧
  (∀ y, y ∈ Icc (lo6 false) (hi6 false) →
    Row6 (group (Ioc y 49.4)) arc6)

theorem measured (hh : MomentRows) (hx : x ∈ Icc lo5 hi5) (hy : y ∈ Icc (lo6 i) (hi6 i)) :
    Measured x y (p i) (q i) := by
  have hs : y ∈ Icc (lo6 false) (hi6 false) :=
    ⟨le_trans (by cases i <;> norm_num [lo6]) hy.1,hy.2.trans (by cases i <;> norm_num [hi6])⟩
  exact ⟨hh.1 x y hx hs,hh.2 y hs,terminal_mass hy⟩

theorem two_sides (ht : T ∈ classical.canonical) (hm : Moved c (refcut θ))
    (he : Entry T θ (moves θ c) a d) (hh : MomentRows)
    (hr : radius T θ (moves θ c) ≤ rad i) (s : Bool) : bands s T i := by
  have hc := control ht hm he (pass_ok i).1 (hr.trans (pass_ok i).2)
  rw [norm_id hm (show |θ-pinned| ≤ 0.00026 from hc.phase_near.trans (by norm_num))] at hr
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := ranges hm hc.phase_near hr
  have hp : 0 < p i := by cases i <;> norm_num [p]
  have ht' := mono_choice classical.Kpos (canonical_policy ht).opt
  intro z hz
  have hy : dir s z ∈ Icc (dir s z) (dir s z) := ⟨le_rfl,le_rfl⟩
  refine ⟨(terminal_D i (dir s z)).trans ?_,le_trans ?_ (upper_bound i (dir s z))⟩
  · cases s
    · have h := (Envelope.left ht' (control_left hc (measured hh h₃ h₄)) (mesh_ok i) hp
        hz.1 hy hz.2).1
      change _ ≤ innerObs classical TwoPass.D T (- -z) at h
      rwa [neg_neg] at h
    exact (Envelope.right ht' (control_right hc (measured hh h₁ h₂)) (mesh_ok i) hp
      hz.1 hy hz.2).1
  cases s
  · have h := (Envelope.left ht' (control_left hc (measured hh h₃ h₄)) (mesh_ok i) hp
      hz.1 hy hz.2).2
    change -innerFit classical TwoPass.D T (- -z) ≤ _ at h
    rwa [neg_neg] at h
  exact (Envelope.right ht' (control_right hc (measured hh h₁ h₂)) (mesh_ok i) hp
    hz.1 hy hz.2).2


end MomentProof
end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeMatrixReduction.lean
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
variable {a b : ℝ}
open Trace Gain MatrixProof
open Allocation RayProof RayProof.Signal
variable {S : ℝ → ℝ}

def GridTests :=
  Grid false 2.1503250588e-23 ∧ Grid true 2.1557988283e-23


end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgePairFinal.lean
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint
variable {S h : ℝ → ℝ}

theorem grid_from_areas (hc : MassCaps) (hn : FloorTests) : GridTests :=
  ⟨from_areas hc hn.1, from_areas hc hn.2⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeCapFinal.lean
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint
variable {S h : ℝ → ℝ}

end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeAreaFinal.lean
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint.Source
variable {S h : ℝ → ℝ}

end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end

-- Source: V14BridgeNoPosteriorAssumption.lean

noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
open Reference RayProof.Midpoint.Source
variable {S h : ℝ → ℝ}

theorem moments_verified : MomentProof.MomentRows :=
  ⟨fun _ _ h k => CheckedQuad.five h k,fun _ h => CheckedQuad.six h⟩


end Wits.Gaussian.V14.Inward.Reach.Joint.WithPhaseRows
end
