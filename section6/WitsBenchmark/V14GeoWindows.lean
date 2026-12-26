/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSuccessor
public import WitsBenchmark.V14GeoCells

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}

structure Windows (T : ℝ → ℝ) (a q : ℝ) : Prop where
  remote : ∀ x ≤ a+(-4.1), T x-a ≤ -5.59
  prior : ∀ x ≤ a, T x-a ≤ 0
  near : ∀ x ∈ Icc (a-2.5) a, -gamma (a-x) ≤ T x-a
  active : ∀ x ∈ Ico a (a+q), 0 ≤ T x-a ∧ T x-a ≤ gamma (x-a)

theorem windows (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hb : Center (R (p.fit T)) b) (hm : R (p.fit T) b < 0.16)
    (ha : Center (R (p.fit T)) a) (hn : R (p.fit T) a < 0.16)
    (hl : 6.193 ≤ a-b) (hu : a-b ≤ 7.222)
    (hx : OutCut (R (p.fit T)) T a r) : Windows T a (r-a) := by
  obtain ⟨_,c,_,hcb,hca,⟨u,h1,v,_,_,ho⟩,_,_,hr⟩ := switch_of_gap_bounds ht hb hm ha hn hl hu
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hw := (Remote.canonical_policy ht).opt
  rw [hk] at hw
  have hc := (ho u).mpr (Or.inl rfl)
  have he := (physical_branch ht h1 hc).1
  have hd := on_both_sides ht hb hm hc h1
    (by rw [abs_le];constructor <;> linarith [hcb.1,hcb.2] : |c-b| ≤ 4.15)
  have hd' := hd.2.2.1
  rw [he] at hd'
  have hv := (Remote.canonical_policy ht).recv
  have hn' : 0 ≤ 2*p.σ := by have := p.hs; positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro x h
    have hu' := ordered (by norm_num) (by linarith [hca.2] : x<c) (hw x) hc
    linarith [le_abs_self (u-b)]
  · intro x h
    have hτ := mono_choice (by norm_num) hw h
    linarith [(own ht hk ha).1]
  · intro x h
    have hi := (hr x ⟨by linarith [h.1,hca.1],h.2⟩).2 (T x) (hw x)
    have hs : a-x ∈ Icc (0:ℝ) 4.2 := by constructor <;> linarith [h.1,h.2]
    have h1' : a+(-1)*(a-x) = x := by ring
    have h2' : a+(-1)*(a-T x) = T x := by ring
    have hh := move_bound (post_cont _) (post_mono _) hn' hv ha hn
      (by norm_num : |(-1:ℝ)|=1) hs (d:=a-T x) (by rw [h1',h2']; exact hw x) (by rwa [h2'])
    linarith [hh.2.2.1]
  intro x h
  rw [add_sub_cancel] at h
  have hi := (hx.2.1 x h).2 (T x) (hw x)
  have hs : x-a ∈ Icc (0:ℝ) 4.2 := by constructor <;> linarith [h.1,h.2,hx.1.2]
  have hh := move_bound (post_cont _) (post_mono _) hn' hv ha hn
    (by norm_num : |(1:ℝ)|=1) hs (d:=T x-a)
    (by rw [one_mul,add_sub_cancel,one_mul,add_sub_cancel]; exact hw x)
    (by rwa [one_mul,add_sub_cancel])
  exact ⟨hh.1,hh.2.2.1⟩

end Wits.Gaussian.V14.Geo
