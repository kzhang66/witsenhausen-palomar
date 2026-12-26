/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracHalfBox

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem measurable_bill (whole : Bool) (g m n : ℝ) : Measurable (bill whole g m n) := by
  have h1 : Measurable (fun t : ℝ => ladder (g*t)) := ladder_meas.comp (by fun_prop : Measurable (fun t => g*t))
  have h2 : Measurable (fun t : ℝ => weight whole (g*(1-t))) := by
    cases whole
    · exact ladder_meas.comp (by fun_prop : Measurable (fun t => g*(1-t)))
    exact measurable_const
  have h3 : Measurable bell := by unfold bell gaussianPDFReal;fun_prop
  unfold bill core harm
  fun_prop

theorem restricted (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 0 < g) (hm : 0 ≤ m) (hn : 0 ≤ n) (a : ℝ) (whole : Bool) :
    IntegrableOn (bill whole g m n) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, bill whole g m n t) ≤
      m*rightPart h a+n*(if whole then R h (a+g) else leftPart h (a+g)) := by
  obtain ⟨h1,h2,h3⟩ := parts hc hb hh hg a
  have h4 : Integrable (second whole h a g) ∧
      (∫ t, second whole h a g t) = (if whole then R h (a+g) else leftPart h (a+g)) := by
    cases whole
    · exact h2
    exact h3
  have hi := (h1.1.const_mul m).add (h4.1.const_mul n)
  let F := (Ioo (0:ℝ) 1).indicator (bill whole g m n)
  have hF : ∀ t, 0 ≤ F t := indicator_nonneg fun t _ => core_nonneg hg.le
    (mul_nonneg hm (ladder_pos _).1.le) (mul_nonneg hn (weight_pos _ _).le) _
  have hL (t : ℝ) : F t ≤ m*fromLeft h a g t + n*second whole h a g t := by
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · rw [show F t = bill whole g m n t from indicator_of_mem ht _]
      exact half_box hg ht hm hn a h whole
    rw [show F t = 0 from indicator_of_notMem ht _]
    obtain ⟨hl,hr,hf⟩ := transport_dom hg.le h a t
    apply add_nonneg (mul_nonneg hm hl)
    apply mul_nonneg hn
    cases whole
    · exact hr
    exact hf
  have hf : Integrable F :=
    hi.mono' ((measurable_bill whole g m n).indicator measurableSet_Ioo).aestronglyMeasurable
      (.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hF t)];exact hL t)
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mp hf,?_⟩
  rw [← integral_indicator measurableSet_Ioo,← h1.2,← h4.2,← integral_const_mul,
    ← integral_const_mul,← integral_add (h1.1.const_mul m) (h4.1.const_mul n)]
  exact integral_mono hf hi hL

end Wits.Gaussian.Local.Charge
