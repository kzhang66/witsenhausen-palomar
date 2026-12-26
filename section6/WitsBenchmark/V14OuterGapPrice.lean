/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterGapSwitch

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Gap

variable {p : Parameters} {s r a v : ℝ} {T f h : ℝ → ℝ}

theorem lower_price (hk : p.k^2 = 0.04) (ht : Remote.Policy p T h)
    (hf : Branch f s r) (ho : ∀ x ∈ Icc s r, Opt (p.k^2) (R h) x (f x))
    (ha : a ∈ Ioo s r) (hc : f a = a) :
    0.03832*(r-a)^2 ≤ minimum (p.k^2) (R h) r := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.adm.sig.aemeasurable).mpr inferInstance
  have hh : Continuous h := by rw [ht.fit]; exact post_cont _
  have hr := R_cont hh (show 0 ≤ 2*p.σ by linarith [p.hs]) ht.recv
  let m := minimum (p.k^2) (R h)
  let G := fun x => m x - 0.03832*(x-a)^2
  let F := fun x => 2*p.k^2*(x-f x) - 2*0.03832*(x-a)
  have hg : ContinuousOn G (Icc a r) := by
    have he : ContinuousOn m (Icc s r) := by
      apply ContinuousOn.congr (f:=fun x => row (p.k^2) (R h) x (f x))
      · have hh' := hf.continuous
        unfold row
        fun_prop
      · exact fun x hx => minimum_achieved (ho x hx)
    exact (he.mono (Icc_subset_Icc ha.1.le le_rfl)).sub (by fun_prop)
  have hd (x : ℝ) (hx : x ∈ Ioo a r) : HasDerivAt G (F x) x := by
    let U := fun y => if y ∈ Icc s r then f y else T y
    have hu (y : ℝ) : Opt (p.k^2) (R h) y (U y) := by
      unfold U
      split
      · exact ho y (by assumption)
      · exact ht.opt _
    have hi : x ∈ Ioo s r := ⟨ha.1.trans hx.1,hx.2⟩
    have he : U =ᶠ[𝓝 x] f := by
      filter_upwards [Ioo_mem_nhds hi.1 hi.2] with y hy using if_pos (Ioo_subset_Icc_self hy)
    have hs := minimum_derivative hu (((hf.derivs _ hi).1.continuousAt).congr he.symm)
    rw [he.eq_of_nhds] at hs
    convert hs.sub ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul 0.03832) using 1
    unfold F;ring
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope G F ha.2 hg hd
  have hn : 0 ≤ F z := by
    have hh' := (hf.difference ha.1.le hz.2.le hz.1.le).2
    unfold F
    rw [hc] at hh'
    rw [hk]
    linarith only [hh']
  have hm : m a ≥ 0 := by
    unfold m
    rw [minimum_achieved (ho a ⟨ha.1.le,ha.2.le⟩),row,hc,sub_self]
    simpa using R_nn h a
  have hfg := (eq_div_iff (sub_pos.mpr ha.2).ne').mp he
  unfold G at hfg
  simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hfg
  change _ ≤ m r
  have hinc : 0 ≤ F z*(r-a) := mul_nonneg hn (sub_nonneg.mpr ha.2.le)
  rw [hfg] at hinc
  exact sub_nonneg.mp (le_trans hm (sub_nonneg.mp hinc))

end Gap

end Wits.Gaussian.V14.Outer
