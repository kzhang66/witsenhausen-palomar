/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZEnvSixth_M
public import WitsBenchmark.V14BridgeBothObs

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
variable {T : ℝ → ℝ} {a b y : ℝ}

theorem center_weight (hm : Measurable T) (y : ℝ) :
    centerWeight T y = weight center T y := by
  rw [centerWeight,density_eq,Z,integral_map hm.aemeasurable (Wcont y).aestronglyMeasurable,
    ←mul_assoc]
  rfl

theorem split (hm : Measurable T) (ha : -49.4 ≤ a) (hb : a ≤ b) (hc : b ≤ 49.4)
    (h₁ : classical.source (Ioc a b) ≠ 0) (h₂ : classical.source (Ioc b 49.4) ≠ 0)
    (h₃ : classical.source (Icc (-49.4) a) ≠ 0) (y : ℝ) :
    let f := weight (Ioc a b) T y
    let g := weight (Ioc b 49.4) T y
    let t := weight (Icc (-49.4) a) T y
    let i := estimate (Ioc a b) T y
    let k := estimate (Ioc b 49.4) T y
    let j := estimate (Icc (-49.4) a) T y
    centerWeight T y = f+g+t ∧ centerMean T y = (f*i+g*k+t*j)/(f+g+t) := by
  intro f g t i k j
  letI : IsProbabilityMeasure (classical.source.map T) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hv : Measurable (fun v => v*Gaussian.W y v) := measurable_id.mul (Wcont y).measurable
  have hz : Integrable (fun x => unitFactor*Gaussian.W y (T x)) classical.source :=
    ((integrable_map_measure (Wcont y).aestronglyMeasurable hm.aemeasurable).mp
      (Zint (classical.source.map T) y)).const_mul _
  have hi : Integrable (fun x => unitFactor*(T x*Gaussian.W y (T x))) classical.source :=
    ((integrable_map_measure hv.aestronglyMeasurable hm.aemeasurable).mp
      (Mint (classical.source.map T) y)).const_mul _
  have hw : weight center T y = f+g+t := by
    unfold f g t
    rw [weight_eq center_pos,weight_eq h₁,weight_eq h₂,weight_eq h₃]
    exact sum_three ha hb hc hz
  have hM : weight center T y*estimate center T y = f*i+g*k+t*j := by
    unfold f g t i k j
    rw [(weighted center_pos hm y).2,(weighted h₁ hm y).2,
      (weighted h₂ hm y).2,(weighted h₃ hm y).2]
    exact sum_three ha hb hc hi
  refine ⟨(center_weight hm y).trans hw,?_⟩
  rw [←hM,←hw,mul_div_cancel_left₀ _ (weighted center_pos hm y).1.ne']
  rfl

theorem earlier (hm : Monotone T) (h₁ : classical.source (Ioc a b) ≠ 0)
    (h₃ : classical.source (Icc (-49.4) a) ≠ 0)
    (hi : Integrable T (group (Ioc a b)))
    (ht : (∫ x, T x ∂group (Ioc a b)) ≤ 35.901) (y : ℝ) :
    estimate (Icc (-49.4) a) T y ≤ 35.96 := by
  letI : IsProbabilityMeasure (group (Ioc a b)) := cond_isProbabilityMeasure h₁
  letI : IsProbabilityMeasure (group (Icc (-49.4) a)) := cond_isProbabilityMeasure h₃
  letI : IsProbabilityMeasure ((group (Icc (-49.4) a)).map T) :=
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
  apply Packet.post_upper
  apply (ae_map_iff hm.measurable.aemeasurable measurableSet_Iic).mpr
  filter_upwards [ae_cond_mem (μ:=classical.source)
    (show MeasurableSet (Icc (-49.4) a) from measurableSet_Icc)] with x hx
  have hh : (∫ _ in Set.univ, T x ∂group (Ioc a b)) ≤ ∫ y, T y ∂group (Ioc a b) := by
    rw [setIntegral_univ]
    apply integral_mono_ae (integrable_const _) hi
    filter_upwards [ae_cond_mem (μ:=classical.source)
      (show MeasurableSet (Ioc a b) from measurableSet_Ioc)] with z hz
    exact hm (hx.2.trans hz.1.le)
  rw [setIntegral_univ,integral_const,probReal_univ,one_smul] at hh
  linarith only [hh,ht]
end Envelope
end Wits.Gaussian.V14.InlineTransfer
