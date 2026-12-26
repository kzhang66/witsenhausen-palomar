/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main146Final_T

@[expose] public section

/-! E.17 join, part A: the paper statement, `initialData` and `Track` for
the cuts of every canonical optimum, from existing theorems. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
set_option autoImplicit false


/-! ### `initialData` and `Track` for the cuts of every canonical optimum -/

theorem seed146 :
    Actual (fun y => startRange y ∧ (y.c ≤ 6.45 → central.holds y) ∧
      ∃ d : Mark, d.tracks y ∧ allow145 d) :=
  fun T ht a p q hw ha hp hq hn hm =>
    ⟨initial_stats (orientations_of_passages all_passages103) canonical_main later132
        T ht a p q hw ha hp hq hn hm,
     initial_box122 T ht a p q hw ha hp hq hn hm,
     coverage145 all_passages103 later132 T ht a p q hw ha hp hq hn hm⟩

theorem track146 {G : Book} (hb : Actual (hit G)) {T : ℝ → ℝ} (ht : T ∈ classical.canonical)
    {a p q : ℝ} (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    Law (stats T a p q) ∧
    Neighbors (stats T a p q) (stats T (leftN ht a) a p) (stats T p q (rightN ht q)) ∧
    EitherRay (hit G) (stats T (leftN ht a) a p) ∧
    Future G (stats T a p q) (stats T p q (rightN ht q))
      (stats T q (rightN ht q) (rightN ht (rightN ht q))) (averageForce classical T p) := by
  have ho := orientations_of_passages all_passages103
  obtain ⟨_,hu,_,hl,hr,_,_⟩ := hb.neighbors ht ho canonical_main later132 hw ha hp hq hn hm
  exact ⟨law T a p q,
    ⟨by simp only [stats,Outer.Ranking.atCut];ring,by simp only [stats,Outer.Ranking.atCut];ring,hl,hr⟩,
    hu,future_of_book hb ht ho canonical_main later132 hw ha hp hq hn hm⟩

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep
end
