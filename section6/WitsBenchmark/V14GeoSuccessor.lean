/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoFar
public import WitsBenchmark.PracSidesFull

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

def Next (f : ℝ → ℝ) (a b : ℝ) :=
  Center f a ∧ Center f b ∧ a<b ∧ ∀ x, Center f x → a<x → b≤x

theorem next_unique (hb : Next f a b) (hz : Next f a z) : b=z :=
  le_antisymm (hb.2.2.2 z hz.2.1 hz.2.2.1) (hz.2.2.2 b hb.2.1 hb.2.2.1)

theorem own (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hx : Center (R (p.fit T)) x) :
    T x=x ∧ Opt 0.04 (R (p.fit T)) x x ∧
      ∀ v, Opt 0.04 (R (p.fit T)) x v → v=x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hr := (Remote.canonical_policy ht).recv
  have hw (v) := wins_every (u:=v) (post_cont _) (post_mono _) (by have := p.hs; positivity) hr hx
  have ho := (Remote.canonical_policy ht).opt x
  rw [hk] at ho
  have he := hw _ ho
  rw [he] at ho
  exact ⟨he,ho,hw⟩

theorem no_intermediate (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hb : Center (R (p.fit T)) b)
    (hcut : OutCut (R (p.fit T)) T a r) (hr : r<b)
    (hw : ∀ x ∈ Ioc r b, OneSide (R (p.fit T)) b x)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hu : r<u) : Next (R (p.fit T)) a b := by
  refine ⟨ha,hb,by linarith [hcut.1.1],?_⟩
  intro x hx hax
  obtain ⟨_,h1,h2⟩ := own ht hk hx
  rcases lt_trichotomy x r with h|h|h
  · have h3 := center_same (actual ht) ha hx ((hcut.2.1 x ⟨hax.le,h⟩).2 x h1)
    exact (hax.ne h3.symm).elim
  · subst x
    exact (hu.ne (h2 u ho).symm).elim
  rcases le_total b x with hb'|hb'
  · exact hb'
  exact (center_same (actual ht) hb hx ((hw x ⟨h,hb'⟩).2 x h1)).ge

structure Incoming (f : ℝ → ℝ) (a b r u : ℝ) : Prop where
  next : Next f a b
  member : u ∈ basin f b
  length : b-u ∈ Ioo (0:ℝ) 0.972
  lower : f b < f u
  right : ∀ x ∈ Ioc r b, OneSide f b x
  smooth : ∀ y ∈ Icc r b, AnalyticAt ℝ (inverseBranch f b) y ∧ 0 < deriv (inverseBranch f b) y
  first : inverseBranch f b r = u
  last : inverseBranch f b b = b

theorem immediate (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hcut : OutCut (R (p.fit T)) T a r)
    (ho : Opt 0.04 (R (p.fit T)) r u) (hu : r<u) (hv : R (p.fit T) u < 0.35) :
    ∃ b, Incoming (R (p.fit T)) a b r u := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨b,h1,h2,h3,h4,h5,h6,h7,h8⟩ := trace_advance (post_cont _) (post_mono _)
    (by have := p.hs; positivity) (Remote.canonical_policy ht).recv ho hu hv
  exact ⟨b,no_intermediate ht hk ha h1 hcut (by linarith [h3.1]) h5 ho hu,h2,h3,h4,h5,h6,h7,h8⟩

theorem incoming_strict (hi : Incoming f a b r u) : StrictMonoOn (inverseBranch f b) (Icc r b) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (hi.smooth x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hi.smooth x (interior_subset hx)).2)

theorem outgoing_piece (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hm : R (p.fit T) a < 0.16)
    (hcut : OutCut (R (p.fit T)) T a r) (hr : r-a ≤ 4.15) :
    (∀ x ∈ Icc a r, BranchData (R (p.fit T)) a x) ∧
    StrictMonoOn (inverseBranch (R (p.fit T)) a) (Icc a r) ∧
    inverseBranch (R (p.fit T)) a a = a ∧
    inverseBranch (R (p.fit T)) a r = leftSignal T r := by
  obtain ⟨h1,h2,_,hu,ho,_⟩ := hcut
  have hall (x) (hx : x ∈ Icc a r) : BranchData (R (p.fit T)) a x := by
    have hs : |x-a| ≤ 4.15 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rcases hx.2.eq_or_lt with h|h
    · subst x
      exact on_both_sides ht ha hm ho hu hs
    have hh := h2 x ⟨hx.1,h⟩
    obtain ⟨u,hv,_⟩ := hh.1
    exact on_both_sides ht ha hm hv (hh.2 u hv) hs
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc := (hall a ⟨le_rfl,by linarith [h1.1]⟩).1
  exact ⟨hall,strict_piece (actual ht) hall,
    wins_every (post_cont _) (post_mono _) (by have := p.hs; positivity)
      (Remote.canonical_policy ht).recv ha hc,(physical_branch ht hu ho).1⟩

end Wits.Gaussian.V14.Geo
