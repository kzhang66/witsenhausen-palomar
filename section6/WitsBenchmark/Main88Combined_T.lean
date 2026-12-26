/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main80Entry_T
public import WitsBenchmark.CP91CutFilter
public import WitsBenchmark.CP105RankSource_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Adjacent.OneSided.LaterVerified.Restored
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option autoImplicit false
set_option Elab.async false
variable {T : ℝ → ℝ} {a p q : ℝ}

theorem orientations_of_passages (h : ∀ V ∈ classical.canonical, Passage classical V) :
    Orientations classical := by
  intro V hv
  obtain ⟨U,hu,hf,_⟩ := Geo.reflected hv
  exact ⟨h V hv,U,hu,hf,h U hu⟩

theorem offset_after_central (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let e := p-(μ T a p+μ T p q)/2
    ∃ C ∈ creditRange classical a p p, ∃ D ∈ creditRange classical p q p,
      |0.08*g*e-(paidMean T p q-paidMean T a p+C-D)| < 0.000118 :=
  offset_from_halves ht (orientations_of_passages hpast) canonical_main he hw ha hp hq hn hm

namespace Sweep
open Outer.Ranking
end Sweep
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData
