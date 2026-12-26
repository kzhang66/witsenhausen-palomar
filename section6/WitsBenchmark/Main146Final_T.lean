/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main143Rank_T
public import WitsBenchmark.Main142Gaps
public import WitsBenchmark.Main141Core_T
public import WitsBenchmark.Main132Cover_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000
set_option Elab.async false
set_option autoImplicit false

def allow145 (d : Mark) : Prop := kept143 d.row d.sub d.gap




/-- Every actual tracked key satisfying the original bounds survives.
This also covers shared endpoints of closed bins. -/
theorem preserve_all145 (pass : ∀ V ∈ classical.canonical, Passage classical V)
    (late : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∀ d : Mark, d.tracks y → reduced106 d → allow145 d) := by
  intro T ht a p q hw ha hp hq hn hm d hd red
  exact ⟨⟨red,gap_cells129 T ht a p q hw ha hp hq hn hm d hd⟩,
    gap_cells140 pass T ht a p q hw ha hp hq hn hm d hd,
    gap_cells142 pass late T ht a p q hw ha hp hq hn hm d hd⟩

theorem coverage145 (pass : ∀ V ∈ classical.canonical, Passage classical V)
    (late : ∀ V ∈ classical.canonical, LaterOnly classical V) :
    Actual (fun y => ∃ d : Mark, d.tracks y ∧ allow145 d) := by
  intro T ht a p q hw ha hp hq hn hm
  obtain ⟨d,hd,red⟩ := covered106 pass late T ht a p q hw ha hp hq hn hm
  exact ⟨d,hd,preserve_all145 pass late T ht a p q hw ha hp hq hn hm d hd red⟩





theorem optimal_closed146 {S h : ℝ → ℝ} (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∀ z ∈ CutSet classical S (-41) 41, 4.60 < T z-leftSignal T z ∧
        (∀ L U, Wits.Gaussian.V14.Staircase.SideLimits classical S z L U → 4.60 < U-L) ∧
        ∀ V, V =ᵐ[classical.source] S → Wits.Gaussian.V14.Staircase.EssentialJump V z 4.60 :=
  every_optimal_closed142 ha ho all_passages103 later132




end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
set_option pp.fullNames true
