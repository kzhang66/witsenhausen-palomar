/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndTextFiniteCost_T
public import WitsBenchmark.PracRuleScale

@[expose] public section

/-! ### V13EndFlowBulk -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {F G : ℝ → ℝ → ℝ}

theorem continuous_slice (h : Continuous (Function.uncurry F)) (a : ℝ) :
    Continuous (F a) := h.comp (continuous_const.prodMk continuous_id)

theorem interior_deriv (hc : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (a l r : ℝ) :
    HasDerivAt (fun t => ∫ x in Ioc l r, F t x) (∫ x in Ioc l r, G a x) a := by
  have hh := isCompact_Icc (a:=a-1) (b:=a+1) |>.prod (isCompact_Icc (a:=l) (b:=r))
  obtain ⟨B,hB⟩ := hh.exists_bound_of_continuousOn hd.continuousOn
  have hb : ∀ᵐ x ∂volume.restrict (Ioc l r), ∀ t ∈ Metric.ball a 1, ‖G t x‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx t ht
    rw [Metric.mem_ball,Real.dist_eq] at ht
    have he := abs_lt.mp ht
    exact hB (t,x) ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,Ioc_subset_Icc_self hx⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound:=fun _ => B) (F:=F) (F':=G) (x₀:=a) (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun t => (continuous_slice hc t).aestronglyMeasurable)
    ((continuous_slice hc a).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (continuous_slice hd a).aestronglyMeasurable hb
    (integrable_const B) (.of_forall fun x t _ => dh t x)).2

theorem fixed_interval (hc : Continuous (Function.uncurry F))
    (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t)
    (a l r : ℝ) :
    HasDerivAt (fun t => ∫ x in l..r, F t x) (∫ x in l..r, G a x) a :=
  (interior_deriv hc hd dh a l r).sub (interior_deriv hc hd dh a r l)

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowSide -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {F G : ℝ → ℝ → ℝ}

def cut (c v t : ℝ) := c + t*v
def motion (F : ℝ → ℝ → ℝ) (a c v t : ℝ) :=
  ∫ x in cut c v a..cut c v t, F t x
def average (F : ℝ → ℝ → ℝ) (a c v t : ℝ) :=
  ∫ u : ℝ in (0:ℝ)..1, F t (cut c v a + ((t-a)*v)*u)

theorem moving_identity (F : ℝ → ℝ → ℝ) (a c v t : ℝ) :
    motion F a c v t = ((t-a)*v) * average F a c v t := by
  unfold motion average
  rw [intervalIntegral.mul_integral_comp_mul_left (f:=fun x => F t (cut c v a + x)),
    intervalIntegral.integral_comp_add_left,mul_zero,add_zero,mul_one,
    show cut c v a + (t-a)*v = cut c v t by unfold cut;ring]

theorem side_deriv (hc : Continuous (Function.uncurry F)) (a c v : ℝ) :
    HasDerivAt (motion F a c v) (v * F a (cut c v a)) a := by
  have hh : Continuous (average F a c v) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun t u => F t (cut c v a + ((t-a)*v)*u))
      (hc.comp (show Continuous (fun p : ℝ × ℝ =>
        (p.1,cut c v a + ((p.1-a)*v)*p.2)) by fun_prop)) _ _
  have he : average F a c v a = F a (cut c v a) := by simp [average]
  rw [hasDerivAt_iff_tendsto_slope,←he]
  refine ((hh.continuousAt.tendsto.mono_left
    (show 𝓝[≠] a ≤ 𝓝 a from nhdsWithin_le_nhds)).const_mul v).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne : t-a ≠ 0 := sub_ne_zero.mpr ht
  rw [slope_def_field,moving_identity,moving_identity,sub_self,zero_mul,zero_mul,sub_zero]
  field_simp

end Wits.Gaussian.V13.Flow
end
end
