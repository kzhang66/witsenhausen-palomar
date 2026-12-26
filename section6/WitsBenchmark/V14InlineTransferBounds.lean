/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferRadii
public import WitsBenchmark.V14InlineTransferPacketData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

def ceiling₁ (e : ℝ) := 44.609 + tiltPrice (47-44.609) (-0.000422) 0.01704 0.00044 1.008 32 e
def ceiling₂ (e : ℝ) := 44.609 + tiltPrice (53-44.609) (-0.000422) 0.01704 0.002551 1.098 7300 e

theorem table_6 :
    ceiling₁ 0.002748 ≤ 44.6124 ∧ ceiling₂ 0.002748 ≤ 44.6431 ∧
    ceiling₁ 0.000219 ≤ 44.6097 ∧ ceiling₂ 0.000219 ≤ 44.6120 ∧
    ceiling₁ 0.000161 ≤ 44.6097 ∧ ceiling₂ 0.000161 ≤ 44.6119 := by
  unfold ceiling₁ ceiling₂ tiltPrice
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [exp_bound (x:= (47-44.609)*(0.002748-(-0.000422))+
      (0.01704+0.002748)^2/2) 7776 100781 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (53-44.609)*(0.002748-(-0.000422))+
      (0.01704+0.002748)^2/2) 26796 102716 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (47-44.609)*(0.000219-(-0.000422))+
      (0.01704+0.000219)^2/2) 1682 100169 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (53-44.609)*(0.000219-(-0.000422))+
      (0.01704+0.000219)^2/2) 5528 100555 100000 (by decide) (by norm_num) (by decide +kernel)]
  · linarith only [exp_bound (x:= (47-44.609)*(0.000161-(-0.000422))+
      (0.01704+0.000161)^2/2) 1542 100155 100000 (by decide) (by norm_num) (by decide +kernel)]
  linarith only [exp_bound (x:= (53-44.609)*(0.000161-(-0.000422))+
    (0.01704+0.000161)^2/2) 5040 100506 100000 (by decide) (by norm_num) (by decide +kernel)]

theorem table_5 :
    35.90+tiltPrice (44.59-35.90) (-0.000265) 0.022 0.00489 1.20 13000 6e-6 < 35.96 ∧
    (0.022+6e-6:ℝ)^2 < 0.0006 ∧ (0.000476:ℝ) ≤ 0.022^2 := by
  refine ⟨?_,by norm_num,by norm_num⟩
  unfold tiltPrice
  linarith only [exp_bound (x:= (44.59-35.90)*(6e-6-(-0.000265))+
    (0.022+6e-6)^2/2) 3000 101 100 (by decide) (by norm_num) (by decide +kernel)]

end Wits.Gaussian.V14.InlineTransfer
