/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapError
public import WitsBenchmark.V14OuterGapSum

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r v d : ℝ} {g G b : ℕ} {T : ℝ → ℝ}

theorem Spread.integrable (h : Spread p T s r v d) (w : ℝ) :
    Integrable (fun z => (w-post (p.source.map T) (w+z))^2) (gaussianReal 0 1) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  have hf : Integrable (fun y => y^2) (p.source.map T) :=
    (integrable_map_measure (by apply Continuous.aestronglyMeasurable;fun_prop)
      h.measurable.aemeasurable).mpr h.finite
  exact R_integrable (post_cont _) (Real.sqrt_nonneg _) (post_growth hf) w

theorem panel (h : Spread p T s r v d) (h₀ : 4.2 ≤ tick g) (h₁ : 7.30 ≤ tick G)
    (h₂ : tick g ≤ d) (h₃ : d+0.42 ≤ tick G) (hb : b ≤ Q p s/Q p r-1)
    (hc : test g G b) : 0.221 < R (post (p.source.map T)) v := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff h.measurable.aemeasurable).mpr inferInstance
  refine risk_lower (post_cont _) (h.integrable v) hc ?_
  intro j _ hj x hx ha
  have hm : tick (j+1) ≤ 4.25 := by
    unfold tick
    have hh : ((j+1:ℕ):ℝ) ≤ 425 := by exact_mod_cast hj
    linarith
  have ht := trace_bound (G:=G) (b:=b) (by linarith only [h₀] : 0 < tick g) hx.1
  exact trace_error h h₀ h₁ h₂ h₃ hb (hx.2.trans hm) ha (val_nonneg _) ht.1 ht.2

theorem exclude74 (h : Spread p T s r v d) (hd : 4.2 ≤ d) (he : d ≤ 7.40)
    (hb : 40000 ≤ Q p s/Q p r-1) : 0.221 < R (post (p.source.map T)) v := by
  by_cases h₁ : d ≤ 6.88
  · apply panel h _ _ _ _ _ part1 <;> norm_num [tick] <;> linarith
  by_cases h₂ : d ≤ 7.33
  · apply panel h _ _ _ _ _ part2 <;> norm_num [tick] <;> linarith
  apply panel h _ _ _ _ _ part3 <;> norm_num [tick] <;> linarith

theorem exclude78 (h : Spread p T s r v d) (hd : 4.2 ≤ d) (he : d ≤ 7.80)
    (hb : 280000 ≤ Q p s/Q p r-1) : 0.221 < R (post (p.source.map T)) v := by
  by_cases h₁ : d ≤ 7.26
  · apply panel h _ _ _ _ _ part4 <;> norm_num [tick] <;> linarith
  by_cases h₂ : d ≤ 7.75
  · apply panel h _ _ _ _ _ part5 <;> norm_num [tick] <;> linarith
  apply panel h _ _ _ _ _ part6 <;> norm_num [tick] <;> linarith

end Gap

end Wits.Gaussian.V14.Outer
