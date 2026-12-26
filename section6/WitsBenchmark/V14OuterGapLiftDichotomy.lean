/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftFirst

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {T h : ℝ → ℝ} {r u v x : ℝ}

theorem Initial.alternatives (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ≤ 49.4) (hv : Opt (p.k^2) (R h) x v) :
    v-u < 0.5 ∨ (5.5 < v-u ∧ 47 < x ∧ (r ≤ 40.40 → 40.34 ≤ r → 44.40 ≤ u → 48.5 < x)) := by
  rcases h₀.avoid hk hD hx hv with ha|ha
  · exact Or.inl ha
  obtain ⟨s,w,hs,hw,he,hc⟩ := h₀.first_crossing hk hD hx hv ha.le
  have hh := hc.jump h₀.scale hk h₀.cut (by linarith only [h₀.cut,hs,hx]) he
  exact Or.inr ⟨by linarith only [hh,hw],(hc.late h₀.scale hk h₀.cut he).trans_le hs,
    fun hr hr' hu => (hc.later h₀.scale hk ⟨hr',hr⟩ hu he).trans_le hs⟩

theorem Initial.dichotomy (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hD : 3.25 ≤ u-r) (hx : x ∈ Ioc r 49.4) :
    (0 ≤ T x-u ∧ T x-u < 0.5) ∨ (5.5 < T x-u ∧ 47 < x ∧
      (r ∈ Icc (40.34:ℝ) 40.40 → 44.40 ≤ u → 48.5 < x)) := by
  rcases h₀.alternatives hk hD hx.2 (h₀.policy.opt x) with hh|hh
  · exact Or.inl ⟨sub_nonneg.mpr (ordered p.Kpos hx.1 h₀.first (h₀.policy.opt x)),hh⟩
  exact Or.inr ⟨hh.1,hh.2.1,fun hr => hh.2.2 hr.2 hr.1⟩

end Lift
end Gap

end Wits.Gaussian.V14.Outer
