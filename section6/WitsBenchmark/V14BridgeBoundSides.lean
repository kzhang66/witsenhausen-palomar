/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeBoundFull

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
open Exterior Remote
variable {T : ℝ → ℝ} {w x a b e l u r s p q y z : ℝ}

theorem restricted {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x in center, f (-x) ∂classical.source) = ∫ x in center, f x ∂classical.source := by
  have hc : MeasurableSet center := measurableSet_Icc
  rw [←integral_indicator hc,←integral_indicator hc]
  apply Eq.trans _ (reflect_int _ (hf.indicator hc))
  refine integral_congr_ae (.of_forall fun x => ?_)
  have he : -x ∈ Exterior.center ↔ x ∈ Exterior.center := by
    constructor <;> intro hx <;> constructor <;> linarith only [hx.1,hx.2]
  change Exterior.center.indicator (fun t => f (-t)) x = Exterior.center.indicator f (-x)
  by_cases h : x ∈ Exterior.center
  · rw [indicator_of_mem h, indicator_of_mem (he.mpr h)]
  rw [indicator_of_notMem h, indicator_of_notMem (mt he.mp h)]

theorem mirror (hm : Measurable T) (y : ℝ) :
    centerWeight (flipLaw T) y = flipDensity (centerWeight T) y ∧
    centerMean (flipLaw T) y = flipLaw (centerMean T) y := by
  have hT : Measurable (flipLaw T) := (hm.comp measurable_neg).neg
  have he (x : ℝ) : Gaussian.W y (flipLaw T x) = Gaussian.W (-y) (T (-x)) := by
    simp only [flipLaw,Gaussian.W,show -T (-x)-y = -(T (-x)- -y) by ring,neg_sq]
  have hf := ((Wcont (-y)).measurable.comp hm)
  have hw : weight center (flipLaw T) y = weight center T (-y) := by
    rw [weight_eq center_pos,weight_eq center_pos]
    simp_rw [he]
    exact restricted (measurable_const.mul hf)
  have hs := (weighted center_pos hm (-y)).1
  have hk : weight center (flipLaw T) y * estimate center (flipLaw T) y =
      -(weight center T (-y)*estimate center T (-y)) := by
    rw [(weighted center_pos hT y).2,(weighted center_pos hm (-y)).2]
    simp_rw [he,flipLaw,neg_mul,mul_neg,integral_neg]
    exact congrArg Neg.neg (restricted (measurable_const.mul (hm.mul hf)))
  rw [hw,←mul_neg] at hk
  refine ⟨?_,mul_left_cancel₀ hs.ne' hk⟩
  rw [flipDensity,center_weight hT,center_weight hm]
  exact hw

structure Inputs (T : ℝ → ℝ) (b p q : ℝ) : Prop where
  data : ∃ (w x : ℝ) (W' W : ℝ → ℝ),
    -49.4 < w ∧ w ≤ x ∧ x ≤ 49.4 ∧
    Row5 (group (Ioc w x)) W' ∧ Row6 (group (Ioc x 49.4)) W ∧
    PacketData (group (Ioc w x)) (fun t => T t-35.9) W' (-0.60) 0.60
      (packetError 0 1.05e-10 8.05e-11) ∧
    PacketData (group (Ioc x 49.4)) (fun t => T t-44.609) W (-0.119) 0.591
      (packetError b 5.55e-16 3.378e-16) ∧
    8.05e-11 ≤ classical.source.real (Ioc w x) ∧
    classical.source.real (Ioc x 49.4) ∈ Icc p q

theorem right (hm : Monotone T) (hd : Inputs T b p q) (hr : Valid b e l u r s)
    (hp : 0 < p) (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    D p e l u a z + P z ≤ centerWeight T y ∧ centerMean T y ≤ upper q e l r s z := by
  obtain ⟨w,x,W',W,ha,hb,hc,h₁,h₂,h₅,h₆,hA,hB⟩ := hd.data
  exact actual hm ha hb hc h₁ h₂ h₅ h₆ hr hA hB hp h₀ hy hz

theorem left (hm : Monotone T) (hd : Inputs (flipLaw T) b p q) (hr : Valid b e l u r s)
    (hp : 0 < p) (h₀ : 38 ≤ a) (hy : y ∈ Icc a z) (hz : z ≤ 53) :
    D p e l u a z + P z ≤ flipDensity (centerWeight T) y ∧
      flipLaw (centerMean T) y ≤ upper q e l r s z := by
  have h : Monotone (flipLaw T) := fun _ _ hh => neg_le_neg (hm (neg_le_neg hh))
  rw [←(mirror hm.measurable y).1,←(mirror hm.measurable y).2]
  exact right h hd hr hp h₀ hy hz

end Envelope
end Wits.Gaussian.V14.InlineTransfer
