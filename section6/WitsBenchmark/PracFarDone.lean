/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarInequalities
public import WitsBenchmark.PracBoundDone

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

theorem long_rectangle (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (hb : 25 ≤ a) (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a)
    (hj : 4.2 ≤ T r-Trace.leftSignal T r) (hu : R (p.fit T) (T r) ≤ 0.24) :
    NearConclusion (R (p.fit T)) a 5.75 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hm := actual_limits ht hs hk hb ha hr hl hw hx hj hu
  have hg := (Remote.canonical_policy ht).recv
  have hh : 0 ≤ 2*p.σ := by have := p.hs;positivity
  apply near_full ht ha hr (by norm_num) le_rfl
  · intro x hxi u ho
    by_contra! hn
    have h1 := field_height hm (post_cont _) hh hg (d:=u-a) ⟨hn.1,hn.2⟩
    rw [add_sub_cancel] at h1
    have h2 := ho a
    unfold row at h2
    linarith only [h1,h2,hr,mul_le_mul_of_nonneg_left hxi.2 (by linarith only [hn.1] : 0 ≤ u-a)]
  · intro x hxi u ho hd
    rcases le_total x 4.55 with hx'|hx'
    · exact (Probe.three_rectangles ht ha hr (L:=4.55) (Or.inl ⟨rfl,rfl⟩)).2.1 x ⟨hxi.1,hx'⟩ u ho hd
    exact ⟨by linarith only [hx',hd],fun h => by linarith only [hx',h.2]⟩
  intro x _ d hd _
  exact (field_curve hm (post_cont _) hh hg (d:=d) ⟨hd.1,hd.2.le⟩).le

theorem lemma_S4_6 (ht : T ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) :
    (∀ ρ L, LocalBox ρ L → R (p.fit T) a ≤ ρ → NearConclusion (R (p.fit T)) a L) ∧
    (25 ≤ a → R (p.fit T) a ≤ 0.22 →
      (∃ r, r ≤ a-2.5 ∧ a-T r ≤ 0.46 ∧ 4.2 ≤ T r-Trace.leftSignal T r ∧
        R (p.fit T) (T r) ≤ 0.24) →
      Reaches (R (p.fit T)) a → NearConclusion (R (p.fit T)) a 5.75) := by
  refine ⟨fun _ _ hb hr => Probe.three_rectangles ht ha hr hb,?_⟩
  rintro hb hr ⟨r,hl,hw,hj,hu⟩ hx
  exact long_rectangle ht hs hk hb ha hr hl hw hx hj hu

end Wits.Gaussian.Local.Low.Far
