/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapForce

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r : ℝ} {T f h : ℝ → ℝ}

theorem traces (ht : Remote.Policy p T h) (hs : s < r)
    (hf : Branch f s r) (he : EqOn T f (Ioo s r)) :
    f r = Trace.leftSignal T r ∧ ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x) := by
  have hn : Tendsto f (𝓝[<] r) (𝓝 (f r)) :=
    (hf.continuous r ⟨hs.le,le_rfl⟩).tendsto.mono_left (nhdsWithin_le_of_mem (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
        with x hx hx' using ⟨le_of_lt hx',le_of_lt hx⟩))
  have hh : f =ᶠ[𝓝[<] r] T := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
      with x hx hx' using (he ⟨hx',hx⟩).symm
  refine ⟨tendsto_nhds_unique (hn.congr' hh) ((mono_choice p.Kpos ht.opt).tendsto_nhdsLT r),?_⟩
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hc : Continuous h := by rw [ht.fit];exact post_cont _
  have hr := R_cont hc (show 0 ≤ 2*p.σ by linarith [p.hs]) ht.recv
  intro x hx
  have hcl : x ∈ closure (Ioo s r) := by rwa [closure_Ioo hs.ne]
  haveI : NeBot (𝓝[Ioo s r] x) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  refine closed_choice hr (tendsto_id.mono_left nhdsWithin_le_nhds)
    ((hf.continuous x hx).mono Ioo_subset_Icc_self).tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [←he hz];exact ht.opt z

end Gap

end Wits.Gaussian.V14.Outer
