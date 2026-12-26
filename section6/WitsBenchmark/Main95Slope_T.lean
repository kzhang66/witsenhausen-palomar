/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.Main94Barrier
public import WitsBenchmark.CP66JointRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Wits.Gaussian.V14.Adjacent.OneSided.LaterVerified.Restored
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
open Outer.Ranking
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ}

/-- The three regimes of interval tests are discharged by the integer tables. -/
theorem slopes95 (hpast : ∀ V ∈ classical.canonical, Passage classical V) :
    ∀ V ∈ classical.canonical, LaterOnly classical V :=
  fun V hv => later_from_passage hv (hpast V hv)

theorem offset_after_central95 (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    let g := μ T p q-μ T a p
    let e := p-(μ T a p+μ T p q)/2
    ∃ C ∈ creditRange classical a p p, ∃ D ∈ creditRange classical p q p,
      |0.08*g*e-(paidMean T p q-paidMean T a p+C-D)| < 0.000118 :=
  offset_after_central ht hpast (slopes95 hpast) hw ha hp hq hn hm


theorem small_gap_barrier95 (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    p^2 - (max a 0)^2 < 73.9665 :=
  small_gap_barrier ht hpast (slopes95 hpast) hw ha hp hq hn hm hg

theorem exclude_rectangle95 {A P : ℝ} (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (hw : p ≤ 34.5) (hA : a ≤ A) (hP : P ≤ p) (h0 : 0 ≤ P)
    (hb : 73.9665 ≤ P^2 - (max A 0)^2)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    μ T p q - μ T a p ∉ Icc (4.2:ℝ) 4.202 :=
  exclude_rectangle ht hpast (slopes95 hpast) hw hA hP h0 hb ha hp hq hn hm

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
end
