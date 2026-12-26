/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterCost
public import Wits.Projection

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
variable {p : Parameters} {T h : ℝ → ℝ} {D : Set ℝ}

theorem scale_prod (μ : Measure ℝ) (c : ENNReal) :
    (c • μ).prod noise = c • μ.prod noise := by
  ext A hA
  rw [Measure.prod_apply hA,Measure.smul_apply,Measure.prod_apply hA,lintegral_smul_measure]

theorem normalized_cost (μ : Measure ℝ) [IsFiniteMeasure μ] (K : ℝ)
    (T h : ℝ → ℝ) (c : ENNReal) :
    J (c • μ) K T h = c.toReal * J μ K T h := by
  rw [J,J,scale_prod,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul]
  ring

theorem finite_refit (hp : p.source D ≠ 0)
    (ht : Admissible (p.source.restrict D) T h) (K : ℝ) :
    fittedJ (p.source.restrict D) K T ≤ J (p.source.restrict D) K T h := by
  let c := (p.source D)⁻¹
  have hc : 0 < c.toReal := by
    unfold c
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hp (measure_ne_top _ _))
  have he : c ≠ ⊤ := ENNReal.inv_ne_top.mpr hp
  letI := cond_isProbabilityMeasure hp
  have ha : Admissible (ProbabilityTheory.cond p.source D) T h := by
    refine ⟨ht.sig,ht.recv,ht.effort.smul_measure he,?_⟩
    rw [ProbabilityTheory.cond,scale_prod]
    exact ht.est.smul_measure he
  have hx : Integrable (fun x : ℝ => x^2) (ProbabilityTheory.cond p.source D) :=
    p.source_moment.1.integrableOn.smul_measure he
  have hh := refit hx ha K
  change J (c • p.source.restrict D) K T (post ((c • p.source.restrict D).map T)) ≤
    J (c • p.source.restrict D) K T h at hh
  have hz : post ((c • p.source.restrict D).map T) = post ((p.source.restrict D).map T) := by
    funext y
    rw [Measure.map_smul _ ht.sig.aemeasurable, post, post, M, M, Z, Z, integral_smul_measure, integral_smul_measure,
      smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hc.ne']
  rw [normalized_cost,normalized_cost,hz] at hh
  exact le_of_mul_le_mul_left hh hc

end Debit

end Wits.Gaussian.V14.Outer
