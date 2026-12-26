/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapLiftAnalytic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap
namespace Lift

variable {p : Parameters} {T h : ℝ → ℝ} {r u v x y : ℝ}

theorem Initial.branch (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04)
    (hv : Opt (p.k^2) (R h) y v) (hn : v-u < 0.5) (hx : x ∈ Ioo r y) :
    AnalyticAt ℝ T x ∧ 0 < deriv T x ∧ deriv T x < 0.25 ∧
    ∀ w, Opt (p.k^2) (R h) x w → w = T x := by
  have hlo (z w : ℝ) (hz : z ∈ Ioo r y) (hw : Opt (p.k^2) (R h) z w) :
      w-u ∈ Ico (0:ℝ) 0.5 :=
    ⟨sub_nonneg.mpr (ordered p.Kpos hz.1 h₀.first hw),
      (sub_le_sub_right (ordered p.Kpos hz.2 hw hv) _).trans_lt hn⟩
  obtain ⟨G,hg,he,hp,hq,hw⟩ := h₀.analytic hk (h₀.policy.opt x) (hlo x _ hx (h₀.policy.opt x))
  have he' : G =ᶠ[𝓝 x] T := by
    filter_upwards [hw,isOpen_Ioo.mem_nhds hx] with z hz hz' using
      hz _ (h₀.policy.opt z) (hlo z _ hz' (h₀.policy.opt z))
  rw [he'.deriv_eq] at hp hq
  exact ⟨hg.congr he',hp,hq,fun w hw' => (hw.self_of_nhds _ hw' (hlo x w hx hw')).symm.trans he⟩

theorem Initial.left_chart (h₀ : Initial p T h r u) (hk : p.k^2 = 0.04) :
    ∃ G : ℝ → ℝ, AnalyticAt ℝ G r ∧ G r=u ∧ 0 < deriv G r ∧ deriv G r < 0.25 ∧
    G =ᶠ[𝓝[>] r] T := by
  obtain ⟨G,hg,he,hp,hq,hw⟩ := h₀.analytic hk h₀.first (by norm_num)
  refine ⟨G,hg,he,hp,hq,?_⟩
  filter_upwards [hw.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show r < r + 3.25 by linarith))] with y hy hy' hy''
  change r < y at hy'
  change y < r+3.25 at hy''
  exact hy _ (h₀.policy.opt y) ⟨sub_nonneg.mpr (ordered p.Kpos hy' h₀.first (h₀.policy.opt y)),
    by linarith only [hy'',h₀.near y ⟨hy',hy''.le⟩]⟩

end Lift
end Gap

end Wits.Gaussian.V14.Outer
