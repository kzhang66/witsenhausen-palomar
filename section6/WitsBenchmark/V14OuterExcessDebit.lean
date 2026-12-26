/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterExcessBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Gap Central Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {c u z x d : ℝ}

def charge (p : Parameters) (z d : ℝ) :=
  let b := (49.4-z)*z/25
  0.08*d*dens p z*(25/z)^2*(1-(1+b)*Real.exp (-b))

theorem source_debit (hp : p.σ = 5) (hz : 0 < z) (hz' : z ≤ 49.4) (hd : 0 ≤ d) :
    (∫ x in Ioc z 49.4, 0.08*d*(x-z) ∂p.source) ≤ charge p z d := by
  let F := fun x => -(0.08*d*dens p z)*(25/z)^2*(1+(x-z)*z/25)*Real.exp (-((x-z)*z/25))
  let f := fun x => 0.08*d*(x-z)*(Real.exp (-((x-z)*z/25))*dens p z)
  have hh (x : ℝ) : HasDerivAt F (f x) x := by
    have h := (((hasDerivAt_id' x).sub_const z).mul_const z).div_const 25
    refine HasDerivAt.congr_deriv ((((h.const_add 1).const_mul (-(0.08*d*dens p z)*(25/z)^2)).fun_mul h.fun_neg.exp)) (Eq.symm ?_)
    unfold f
    field_simp
    ring
  have hi : IntervalIntegrable f volume z 49.4 := Continuous.intervalIntegrable (by unfold f;fun_prop) _ _
  rw [integrate_density p _ hz']
  refine le_trans (b:=∫ x in z..49.4, f x)
    (intervalIntegral.integral_mono_on hz' (Continuous.intervalIntegrable
      (by have := continuous_dens hp;fun_prop) _ _) hi ?_) ?_
  · intro x hx
    have hx' : 0 ≤ x-z := sub_nonneg.mpr hx.1
    unfold f
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he := dens_change hp z (x-z)
    rw [add_sub_cancel] at he
    rw [he]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (gaussianPDFReal_nonneg ..)
    linarith only [sq_nonneg (x-z)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hh x) hi]
  unfold F charge
  simp only [sub_self,zero_mul,zero_div,neg_zero,Real.exp_zero,mul_one,add_zero]
  exact le_of_eq (by ring)

theorem integrated_loss (h₀ : Gap.Lift.Initial p T h c u) (hk : p.k^2 = 0.04)
    (hc : c < z) (hz : T z-u < 0.5)
    (hs : (z = 47 ∧ 43.18 ≤ u ∧ d = 13.6) ∨ (z = 48.5 ∧ 44.4 ≤ u ∧ d = 11.2)) :
    (∫ x in Ioc z 49.4, extra p h (Trace.leftSignal T z) x ∂p.source) ≤ charge p z d := by
  have ht : 0 < z ∧ z ≤ 49.4 ∧ 0 ≤ d := by
    rcases hs with h|h <;> exact ⟨by linarith only [h.1],by linarith only [h.1],by linarith only [h.2.2]⟩
  refine le_trans ?_ (source_debit h₀.scale ht.1 ht.2.1 ht.2.2)
  refine integral_mono_of_nonneg (.of_forall fun x => ?_)
    ((show Continuous (fun x => 0.08*d*(x-z)) by fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self) ?_
  · rw [extra,minimum_achieved (h₀.policy.opt x)]
    exact sub_nonneg.mpr (h₀.policy.opt _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact loss_bound h₀ hk hc hz (Ioc_subset_Icc_self hx) hs
end Debit

end Wits.Gaussian.V14.Outer
