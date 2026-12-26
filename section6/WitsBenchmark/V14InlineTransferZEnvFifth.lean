/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferRows
public import WitsBenchmark.V14InlineTransferMix_M
public import Wits.Suffix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V W : ℝ → ℝ} {m y z : ℝ}

structure Row5 (ν : Measure ℝ) (W : ℝ → ℝ) : Prop where
  mean : (∫ x, W x ∂ν) ∈ Icc (-0.000265:ℝ) (-0.000229)
  variance : (∫ x, W x^2 ∂ν) ≤ 0.000476
  n : (∫ x, N (44.59-35.90) (W x) ∂ν) ≤ 0.00489
  d : sqrt (∫ x, N₁ (44.59-35.90) (W x)^2 ∂ν) ≤ 1.20

def P (z : ℝ) := if z ≤ 47 then 0.9997*8.04e-11*unitFactor*Gaussian.W z 35.898 else 0

theorem P_pos (hz : z ≤ 47) : 0 < P z := by
  rw [P,if_pos hz]
  exact mul_pos (mul_pos (by norm_num) norm_pos) (Wpos _ _)

theorem P_step (hy : 38 ≤ y) (hyz : y ≤ z) (hz : z ≤ 47) : P z ≤ P y := by
  rw [P,P,if_pos hz,if_pos (hyz.trans hz)]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) norm_pos.le)
  unfold Gaussian.W
  apply exp_le_exp.mpr
  linarith only [pow_le_pow_left₀ (show 0 ≤ y-35.898 by linarith only [hy])
    (sub_le_sub hyz le_rfl) 2]

theorem fifth (hp : PacketData ν V W (-0.60) 0.60 (packetError 0 1.05e-10 8.05e-11))
    (h : Row5 ν W) (hm : 8.05e-11 ≤ m) (hy : 38 ≤ y) (hyz : y ≤ z) :
    let f := density ν (fun x => 35.9 + V x) m y
    let g := posterior ν V 35.9 y
    (35.9+(∫ x, V x ∂ν) ≤ 35.901) ∧
      0 < f ∧ P z ≤ f ∧ g ≤ 36.5 ∧ (z < 44.59 → g ≤ 35.96) := by
  intro f g
  obtain ⟨hr,hc,ht⟩ := row_5 hp h.mean h.variance h.n h.d
  have hh := density5 hp.moments.1 hm hy hr hc
  rw [show (35.90:ℝ)=35.9 by norm_num] at hh hr ht
  have hf : 0 < f := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num : (0:ℝ) < 0.9997 * 8.04e-11) norm_pos) (Wpos y 35.898)) hh
  refine ⟨hr.2,hf,?_,?_,fun hz =>
    ((posterior_mono hp.v _ (by linarith only [hyz,hz] : y ≤ 44.59)).trans ht.le)⟩
  · by_cases hz : z ≤ 47
    · have hp' := P_step hy hyz hz
      conv_rhs at hp' => rw [P,if_pos (hyz.trans hz)]
      exact hp'.trans hh
    rw [P,if_neg hz]
    exact hf.le
  have hs : Measurable (fun x => 35.9 + V x) := measurable_const.add hp.v
  letI : IsProbabilityMeasure (ν.map (fun x => 35.9 + V x)) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  unfold g
  rw [posterior_eq hp.v]
  apply Packet.post_upper
  apply (ae_map_iff hs.aemeasurable measurableSet_Iic).mpr
  filter_upwards [hp.range] with x hx
  linarith only [hx.1.2]
end Envelope
end Wits.Gaussian.V14.InlineTransfer
