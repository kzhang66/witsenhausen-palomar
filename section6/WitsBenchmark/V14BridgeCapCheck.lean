/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCapPrice
public import WitsBenchmark.V14BridgePairReceipt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof.Midpoint.Estimate
open Reference Outer Central
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
variable {r x : ℝ}
open SplitTotals Signal
theorem identity (r : ℝ) : ceilingMass true r = Outer.Q classical r := by
  change classical.source.real (Ici r) = classical.source.real (Ioi r)
  unfold Measure.real
  rw [measure_congr (Ioi_ae_eq_Ici (μ := classical.source) (a := r))]

theorem mass_caps : MassCaps := by
  constructor
  · rw [shareLo,identity,shareAll]
    simpa only [Nat.cast_ofNat,show (49400:ℝ)/1000 = 49.4 by norm_num,
      show (4:ℝ)/10000 = 0.0004 by norm_num] using
      tail_ceiling (le_refl 49400) (by decide) base_test
  intro j
  have h : j.val < weights.length := by
    rw [show weights.length = 1001 by decide +kernel]
    exact j.isLt
  have ht := tail_ceiling (Nat.le_add_right 49400 j.val) (by decide) (member_test h all_test)
  rw [shareHi,identity,edge,amount,raw]
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_ofNat,
    show ((49400:ℝ)+j.val) / 1000 = 49.4+j.val/(1000:ℝ) by ring,
    show (9996:ℝ)/10000 = 0.9996 by norm_num] at ht
  exact ht
end Wits.Gaussian.V14.RayProof.Midpoint.Estimate
