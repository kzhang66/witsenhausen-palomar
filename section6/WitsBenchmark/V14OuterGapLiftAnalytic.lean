/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftDichotomy
public import WitsBenchmark.PracTraceChart

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

open Wits.Dual Local.Low
variable {p : Parameters} {T h : ℝ → ℝ} {r u v x : ℝ}

theorem Initial.analytic (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) x v) (hn : v-u ∈ Ico (0:ℝ) 0.5) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G x ∧ G x=v ∧ 0 < deriv G x ∧ deriv G x < 0.25 ∧
    ∀ᶠ y in 𝓝 x, ∀ w, Opt (p.k^2) (R h) y w → w-u ∈ Ico (0:ℝ) 0.5 → G y=w := by
  have hA := risk_analytic h₀.continuous (by linarith [p.hs] : 0 ≤ 2*p.σ) h₀.policy.recv
  let F := inverseState (p.k^2) (R h)
  have ha (y : ℝ) : AnalyticAt ℝ F y := analytic_state _ hA y
  have hder (w : ℝ) (hw : w-u ∈ Icc (0:ℝ) 0.5) : 4 < deriv F w := by
    have hd : HasDerivAt F (1+(2*p.k^2)⁻¹*deriv (deriv (R h)) w) w :=
      (hasDerivAt_id' w).add (((hA w).deriv.differentiableAt.hasDerivAt).const_mul _)
    have h₂ := h₀.curvature hw
    rw [add_sub_cancel] at h₂
    rw [hd.deriv,hk]
    norm_num
    linarith only [h₂]
  have h₂ := hder v ⟨hn.1,hn.2.le⟩
  have h₃ : 0 < deriv F v := by linarith
  obtain ⟨G,hg,he,hm,hg'⟩ := chart_inverse (ha v) h₃ (inverse_state p.Kpos hA hv)
  refine ⟨G,hg,he,by rw [hm];positivity,?_,?_⟩
  · rw [hm,inv_eq_one_div,div_lt_iff₀ h₃];linarith only [h₂]
  have hu := hder u (by norm_num)
  have hh : ∀ᶠ w in 𝓝 u, 4 < deriv F w := (ha u).deriv.continuousAt (Ioi_mem_nhds hu)
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp hh
  have hl (w : ℝ) (hw : w-u ∈ Ico (0:ℝ) 0.5) : w ∈ Ioo (u-ε) (u+0.5) :=
    ⟨by linarith only [hε,hw.1],by linarith only [hw.2]⟩
  have hmono : StrictMonoOn F (Ioo (u-ε) (u+0.5)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun w _ => (ha w).continuousAt.continuousWithinAt) ?_
    intro w hw
    have hw' := interior_subset hw
    apply lt_trans (by norm_num : (0:ℝ) < 4)
    rcases le_or_gt u w with hl'|hl'
    · exact hder w ⟨by linarith only [hl'],by linarith only [hw'.2]⟩
    apply he'
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [hε,hw'.1,hl']
  have hp : ∀ᶠ y in 𝓝 x, G y ∈ Ioo (u-ε) (u+0.5) :=
    hg.continuousAt (isOpen_Ioo.mem_nhds (by rw [he];exact hl v hn))
  filter_upwards [hp,hg'] with y hy hy'
  intro w hw hw'
  exact hmono.injOn hy (hl w hw') (hy'.trans (inverse_state p.Kpos hA hw).symm)

end Lift
end Gap

end Wits.Gaussian.V14.Outer
