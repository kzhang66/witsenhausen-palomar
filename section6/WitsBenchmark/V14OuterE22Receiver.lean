/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterE22Stopped

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {z x d : ℝ}

theorem finite_J_row {μ : Measure ℝ} [IsFiniteMeasure μ] {S : ℝ → ℝ}
    (ha : Admissible μ S h) (K : ℝ) :
    J μ K S h = ∫ x, row K (R h) x (S x) ∂μ := by
  unfold J row
  have hi : Integrable (fun x => R h (S x)) μ := ha.est.integral_prod_left
  rw [integral_add (ha.effort.const_mul _) hi,integral_const_mul,integral_prod _ ha.est]
  rfl

theorem stop_receiver (ht : Policy p T h) (hk : p.k^2 = 0.04) (hz : 0 ≤ z)
    (h₁ : (∫ x, overrun p T h z x ∂p.source) ≤ charge p z d)
    (h₂ : (∫ x, overrun p (flipLaw T) (flipLaw h) z x ∂p.source) ≤ charge p z d) :
    Admissible (p.source.restrict (Icc (-49.4) 49.4)) (stopped T z) h ∧
    J (p.source.restrict (Icc (-49.4) 49.4)) 0.04 (stopped T z) h ≤ p.optimum+2*charge p z d := by
  let μ := p.source
  let X := Remote.score p T h
  let A := overrun p T h z
  let B := fun x => overrun p (flipLaw T) (flipLaw h) z (-x)
  have hi : Integrable X μ := (ht.adm.effort.const_mul _).add ht.adm.est.integral_prod_left
  have ha : Integrable A μ := overrun_integrable ht z
  have hb : Integrable B μ := by
    have hh : Integrable (overrun p (flipLaw T) (flipLaw h) z) (μ.map (fun x => -x)) := by
      rw [show μ.map (fun x => -x) = μ from reflect_map _]
      exact overrun_integrable (reflect_policy ht) z
    exact hh.comp_measurable measurable_neg
  have he : Remote.score p (stopped T z) h =ᵐ[μ.restrict (Icc (-49.4) 49.4)] fun x => X x + A x + B x := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact stop_score ht hz hx
  have hc : Continuous h := by
    letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
    rw [ht.fit]
    exact post_cont _
  have hh : Admissible (μ.restrict (Icc (-49.4) 49.4)) (stopped T z) h :=
    admissible_of_row p.Kpos (stop_measurable ht.adm.sig z) hc
      (by have := p.hs;positivity) ht.recv (((hi.add ha).add hb).integrableOn.congr he.symm)
  refine ⟨hh,?_⟩
  rw [←hk,finite_J_row hh]
  exact le_trans (integral_congr_ae he).le (le_trans
    (setIntegral_le_integral ((hi.add ha).add hb)
      (.of_forall fun x => add_nonneg (add_nonneg
        (add_nonneg (mul_nonneg p.Kpos.le (sq_nonneg _)) (R_nn h (T x)))
        (overrun_nonneg ht z x)) (overrun_nonneg (reflect_policy ht) z (-x)))) (by
    have hu : (∫ x, X x ∂μ) = p.optimum := by
      rw [←ht.best,cost,J_row ht.adm]
      rfl
    have hv : (∫ x, B x ∂μ) ≤ charge p z d :=
      (reflect_int _ (overrun_measurable (reflect_policy ht) z)).le.trans h₂
    have hw : (∫ x, A x ∂μ) ≤ charge p z d := h₁
    have hii : Integrable (fun x => X x+A x) μ := hi.add ha
    rw [integral_add hii hb,integral_add hi ha,hu]
    linarith only [hv,hw]))
end Debit

end Wits.Gaussian.V14.Outer
