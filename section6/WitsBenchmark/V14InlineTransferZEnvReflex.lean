/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZEnvSixth_M
public import WitsBenchmark.V14InlineTransferZZMass

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference (classical)
namespace Envelope
variable {a b l u e : ℝ} {V W : ℝ → ℝ}

theorem reverse_measure (a b : ℝ) :
    (group (Ioc (-b) (-a))).map (fun x => -x) = group (Ioc a b) := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  have hn : classical.source.map (fun x => -x) = classical.source := Remote.reflect_map _
  have he : (fun x : ℝ => -x) ⁻¹' Ioc a b = Ico (-b) (-a) := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hs : Ico (-b) (-a) =ᵐ[classical.source] Ioc (-b) (-a) :=
    Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc
  have hh := Measure.map_apply (μ:=classical.source)
    (f:=fun x : ℝ => -x) measurable_neg (measurableSet_Ioc (a:=a) (b:=b))
  have hr := Measure.restrict_map (μ:=classical.source)
    (show Measurable (fun x : ℝ => -x) from measurable_neg) (measurableSet_Ioc (a:=a) (b:=b))
  rw [hn,he,measure_congr hs] at hh
  rw [hn,he,Measure.restrict_congr_set hs] at hr
  rw [group,group,ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_smul,←hh,←hr]
  all_goals exact Measurable.aemeasurable (by fun_prop)

theorem reverse_packet (h : PacketData (group (Ioc a b)) V W l u e) :
    PacketData (group (Ioc (-b) (-a))) (fun x => V (-x)) (fun x => W (-x)) l u e := by
  have he : MeasurePreserving (fun x : ℝ => -x) (group (Ioc (-b) (-a))) (group (Ioc a b)) :=
    ⟨measurable_neg,reverse_measure a b⟩
  refine ⟨h.v.comp measurable_neg,h.w.comp measurable_neg,he.quasiMeasurePreserving.ae h.range,?_⟩
  have hh := integral_map (μ:=group (Ioc (-b) (-a))) 
    (show Measurable (fun x : ℝ => -x) from measurable_neg).aemeasurable ((h.v.sub h.w).pow_const 2).aestronglyMeasurable
  rw [reverse_measure] at hh
  apply le_trans _ h.err
  exact Real.sqrt_le_sqrt hh.ge

end Envelope
end Wits.Gaussian.V14.InlineTransfer
