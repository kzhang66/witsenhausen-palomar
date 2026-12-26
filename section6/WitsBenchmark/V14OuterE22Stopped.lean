/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterCharge
public import Wits.RemoteReflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Debit
open Remote Parameters
variable {p : Parameters} {T h : ℝ → ℝ} {z x a : ℝ}

def stopped (T : ℝ → ℝ) (z x : ℝ) :=
  if z < x then Trace.leftSignal T z else
  if z < -x then -Trace.leftSignal (flipLaw T) z else T x

def overrun (p : Parameters) (T h : ℝ → ℝ) (z : ℝ) :=
  (Ioc z 49.4).indicator (extra p h (Trace.leftSignal T z))

theorem stop_measurable (ht : Measurable T) (z : ℝ) : Measurable (stopped T z) := by
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
  exact Measurable.ite (measurableSet_lt measurable_const measurable_neg) measurable_const ht

theorem extra_cont (ht : Policy p T h) (a : ℝ) : Continuous (extra p h a) := by
  have he : extra p h a = fun x => row (p.k^2) (R h) x a - Remote.score p T h x := by
    funext x
    rw [extra,minimum_achieved (ht.opt x)]
    rfl
  rw [he]
  apply Continuous.sub _ (Remote.score_cont ht)
  unfold row
  fun_prop

theorem overrun_measurable (ht : Policy p T h) (z : ℝ) :
    Measurable (overrun p T h z) := (extra_cont ht _).measurable.indicator measurableSet_Ioc

theorem overrun_integrable (ht : Policy p T h) (z : ℝ) :
    Integrable (overrun p T h z) p.source := by
  rw [overrun,integrable_indicator_iff measurableSet_Ioc]
  exact (extra_cont ht _).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem overrun_nonneg (ht : Policy p T h) (z x : ℝ) : 0 ≤ overrun p T h z x := by
  apply indicator_nonneg
  intro y _
  rw [extra,minimum_achieved (ht.opt y)]
  exact sub_nonneg.mpr (ht.opt _ _)

theorem reflected_min (ht : Policy p T h) (x : ℝ) :
    minimum (p.k^2) (R (flipLaw h)) (-x) = Remote.score p T h x := by
  rw [minimum_achieved ((reflect_policy ht).opt (-x)),row,reflect_risk ht.adm.recv]
  simp only [flipLaw,neg_neg,Remote.score,row]
  ring

theorem stop_score (ht : Policy p T h) (hz : 0 ≤ z) (hx : x ∈ Icc (-49.4) 49.4) :
    Remote.score p (stopped T z) h x = Remote.score p T h x + overrun p T h z x +
      overrun p (flipLaw T) (flipLaw h) z (-x) := by
  unfold overrun
  by_cases h₁ : z < x
  · rw [indicator_of_mem (show x ∈ Ioc z 49.4 from ⟨h₁,hx.2⟩),
      indicator_of_notMem (show -x ∉ Ioc z 49.4 from fun h => by linarith only [h.1,hz,h₁]),
      extra,minimum_achieved (ht.opt x)]
    unfold Remote.score stopped
    rw [if_pos h₁]
    ring
  rw [indicator_of_notMem (show x ∉ Ioc z 49.4 from fun h => h₁ h.1)]
  by_cases h₂ : z < -x
  · rw [indicator_of_mem (show -x ∈ Ioc z 49.4 from ⟨h₂,by linarith only [hx.1]⟩),
      extra,reflected_min ht,row,reflect_risk ht.adm.recv]
    unfold Remote.score stopped row
    rw [if_neg h₁,if_pos h₂]
    ring
  rw [indicator_of_notMem (show -x ∉ Ioc z 49.4 from fun h => h₂ h.1)]
  unfold Remote.score stopped
  rw [if_neg h₁,if_neg h₂,add_zero,add_zero]
end Debit

end Wits.Gaussian.V14.Outer
