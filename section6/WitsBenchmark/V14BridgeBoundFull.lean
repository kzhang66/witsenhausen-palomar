/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZEnvPack
public import WitsBenchmark.V14BridgeBoundCenter

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
open Reference (classical)
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

namespace Envelope
open Exterior
variable {T W W' : ℝ → ℝ} {w x a b e l u r s p q y z : ℝ}

theorem actual
    (hm : Monotone T) (ha : -49.4 < w) (hb : w ≤ x) (hc : x ≤ 49.4)
    (h₁ : Row5 (group (Ioc w x)) W')
    (h₂ : Row6 (group (Ioc x 49.4)) W)
    (h₅ : PacketData (group (Ioc w x)) (fun t => T t-35.9) W' (-0.60) 0.60
      (packetError 0 1.05e-10 8.05e-11))
    (h₆ : PacketData (group (Ioc x 49.4)) (fun t => T t-44.609) W (-0.119) 0.591
      (packetError b 5.55e-16 3.378e-16))
    (hr : Valid b e l u r s)
    (hA : 8.05e-11 ≤ classical.source.real (Ioc w x))
    (hB : classical.source.real (Ioc x 49.4) ∈ Icc p q) (hp : 0 < p)
    (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    D p e l u a z + P z ≤ centerWeight T y ∧ centerMean T y ≤ upper q e l r s z := by
  have h₃ : classical.source (Icc (-49.4) w) ≠ 0 := by
    intro h
    have he := gaussianReal_absolutelyContinuous' 0 classical.Vpos h
    rw [Real.volume_Icc,ENNReal.ofReal_eq_zero] at he
    linarith only [he,ha]
  have h₄ : classical.source (Ioc w x) ≠ 0 := by
    intro h
    norm_num [Measure.real,h] at hA
  have h₇ : classical.source (Ioc x 49.4) ≠ 0 := by
    intro h
    have hh := hp.trans_le hB.1
    simp [Measure.real,h] at hh
  letI : IsProbabilityMeasure (group (Ioc w x)) := cond_isProbabilityMeasure h₄
  letI : IsProbabilityMeasure (group (Ioc x 49.4)) := cond_isProbabilityMeasure h₇
  have he : (fun t => 35.9+(T t-35.9)) = T := by funext t;ring
  have he' : (fun t => 44.609+(T t-44.609)) = T := by funext t;ring
  have hi := h₅.moments.1.integrable (by norm_num)
  have ht : Integrable (fun t => 35.9+(T t-35.9)) (group (Ioc w x)) :=
    (integrable_const _).add hi
  have hh := (fifth h₅ h₁ hA (h₀.trans hy.1) hy.2).1
  have hs : (∫ t, T t ∂group (Ioc w x)) ≤ 35.901 := by
    have hh' : (∫ t, 35.9+(T t-35.9) ∂group (Ioc w x)) ≤ 35.901 := by
      rw [integral_add (integrable_const _) hi]
      simpa using hh
    rwa [he] at hh'
  rw [he] at ht
  have hj := earlier hm h₄ h₃ ht hs y
  have hq := combine h₅ h₆ h₁ h₂ hr hA hB hp.le h₀ hy hz (weighted h₃ hm.measurable y).1.le hj
  dsimp only at hq
  rw [posterior_eq h₅.v,posterior_eq h₆.v,he,he'] at hq
  obtain ⟨hc₁,hc₂⟩ := split hm.measurable ha.le hb hc h₄ h₇ h₃ y
  rw [hc₁,hc₂]
  exact hq

end Envelope
end Wits.Gaussian.V14.InlineTransfer
