/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main93Cells
public import WitsBenchmark.Main93Ratio_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
open Parameters Reference Remote Trace Gain MatrixProof Adjacent Transfer Central Local TableBound
open PacketEstimate Saving.Near Adjacent.OneSided Geo.OuterTrial.FineGate V13.Discrete
open Wits.Gaussian.V14.Staircase.Central77
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option autoImplicit false
variable {T : ℝ → ℝ} {a p q : ℝ}

/-- A local mass-ratio constraint on the reflected side of a small mean gap. -/
theorem small_gap_ratio (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    weight a p / weight p q < 3.39 := by
  refine lt_of_not_ge ?_
  intro hr
  have ho := orientations_of_passages hpast
  have hc := canonical_main
  obtain ⟨l,r⟩ := pair ht (ho T ht).1 (hc _ ht) (he _ ht) hw ha hp hq hn hm
  have hs := (quantitative ht (ho T ht).1 (hc _ ht) (he _ ht)
    (hw.1.trans hm.1.le) hw.2 hp hq hm).1
  have h₁ := (r.mean_residual ht l.jump hw.2 (hw.1.trans hm.1.le) hs).1
  have h₂ := r.mean_risk ht hs
  rw [shift_mean_risk ht] at h₂
  have hf := (twin_packets ht ho hc he hw ha hp hq hn hm).2.1
  have hh := pilot_paid hf hg hr
  have hn' : 0 ≤ halfPaid (signal T p q) :=
    integral_nonneg (fun _ => sq_nonneg _)
  unfold paidMean at h₁
  linarith only [hh,hn',h₁,h₂]

/-- Covers the P2B pilot k=0,row=831,sub=0,gap=0 without a C++ tie assumption.
    The conclusion holds through 34.5 whenever the preceding source width is at least 4.569. -/
theorem exclude_pilot_region (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (831/80:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hl : 4.569 ≤ p-a) :
    μ T p q - μ T a p ∉ Icc (4.2:ℝ) 4.202 := by
  intro hg
  exact not_lt_of_ge (pilot_ratio hw.1 hl hm.1)
    (small_gap_ratio ht hpast he ⟨(by norm_num : (0:ℝ) ≤ 831/80).trans hw.1,hw.2⟩ ha hp hq hn hm hg)
end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
