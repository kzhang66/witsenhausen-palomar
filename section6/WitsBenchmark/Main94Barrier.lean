/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main93Final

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

/-- A continuous exclusion test. The best nonnegative left shift stops
    at the previous switch or at zero, whichever is to the right. -/
theorem small_gap_barrier (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ∈ Icc (0:ℝ) 34.5)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q)
    (hg : μ T p q - μ T a p ∈ Icc (4.2:ℝ) 4.202) :
    p^2 - (max a 0)^2 < 73.9665 := by
  have hr := small_gap_ratio ht hpast he hw ha hp hq hn hm hg
  refine lt_of_not_ge ?_
  intro hb
  have hd := sub_nonneg.mpr (max_le hn.1.le hw.1)
  apply (not_le_of_gt hr)
  refine shift_ratio hd (by rw [sub_sub_cancel];exact le_max_left _ _) hm.1 ?_
  have hl : (147933:ℝ)/100000 ≤ p*(p-max a 0)/25 - (p-max a 0)^2/50 := by
    linarith only [hb]
  have h := lower_exp (x:=p*(p-max a 0)/25 - (p-max a 0)^2/50)
    147933 100000 4390000 (by decide) (by norm_num;exact hl) (by decide +kernel)
  exact le_trans (by norm_num) h

/-- Entire rectangles of source coordinates can be discarded using
    only the upper endpoint of the previous and lower of the next. -/
theorem exclude_rectangle {A P : ℝ} (ht : T ∈ classical.canonical)
    (hpast : ∀ V ∈ classical.canonical, Passage classical V)
    (he : ∀ V ∈ classical.canonical, LaterOnly classical V)
    (hw : p ≤ 34.5) (hA : a ≤ A) (hP : P ≤ p) (h0 : 0 ≤ P)
    (hb : 73.9665 ≤ P^2 - (max A 0)^2)
    (ha : a ∈ jumps T) (hp : p ∈ jumps T) (hq : q ∈ jumps T)
    (hn : MatrixProof.Next T a p) (hm : MatrixProof.Next T p q) :
    μ T p q - μ T a p ∉ Icc (4.2:ℝ) 4.202 := by
  intro hg
  have r := small_gap_barrier ht hpast he ⟨h0.trans hP,hw⟩ ha hp hq hn hm hg
  exact (not_le_of_gt r) (hb.trans (sub_le_sub (pow_le_pow_left₀ h0 hP 2)
    (pow_le_pow_left₀ (le_max_right a 0) (max_le_max hA le_rfl) 2)))

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Pilot93
