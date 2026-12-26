/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayJoin
public import WitsBenchmark.PracWayEdge0_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Probe
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000
open Real (exp)
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p q : P} {f g : B} {F G : Q}

variable {ρ K L J s : ℝ}
theorem edge_a (hd : d ∈ Icc (1.55:ℝ) 3.4) :
    ∃ l r, d ∈ Icc l r ∧ Arc l r 4.35 3.32 := by
  rcases le_total d 1.748 with h|h
  · exact ⟨_,_,⟨hd.1,h⟩,arc0⟩
  rcases le_total d 3.32 with h1|h1
  · exact ⟨_,_,⟨h,h1⟩,arc1⟩
  exact ⟨_,_,⟨h1,hd.2⟩,arc2⟩

theorem edge_b (hd : d ∈ Icc (3.4:ℝ) 5.4) :
    ∃ l r, d ∈ Icc l r ∧ Arc l r 3.34 2.96 := by
  rcases le_total d 4.072 with h|h
  · exact ⟨_,_,⟨hd.1,h⟩,arc3⟩
  rcases le_total d 4.373 with h1|h1
  · exact ⟨_,_,⟨h,h1⟩,arc4⟩
  rcases le_total d 4.6 with h2|h2
  · exact ⟨_,_,⟨h1,h2⟩,arc5⟩
  rcases le_total d 4.867 with h3|h3
  · exact ⟨_,_,⟨h2,h3⟩,arc6⟩
  exact ⟨_,_,⟨h3,hd.2⟩,arc7⟩

open Parameters
theorem eq_S4_5 {T : ℝ → ℝ} {p : Parameters} (ht : T ∈ p.canonical)
    (hrow : TravelSpec ρ K L J) (ho : Opt 0.04 (R (p.fit T)) r u)
    (hp : Opt 0.04 (R (p.fit T)) (r+s) (u+d))
    (hr : R (p.fit T) u ≤ ρ) (hd : 1.5 ≤ u-r) :
    let e := min (u-r) 4.6-1.5
    (d ∈ Icc (0.06:ℝ) 1.47 → min ((K+0.28*e)*d) (L+0.65*e) ≤ s) ∧
    (d ∈ Icc (1.47:ℝ) 3.4 → L+0.65*e ≤ s) ∧
    (3.4 ≤ d → J+0.8*e ≤ s) := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  let e := min (u-r) 4.6-1.5
  have he : e ∈ Icc (0:ℝ) 3.1 :=
    ⟨sub_nonneg.mpr (le_min hd (by norm_num)),by unfold e;linarith only [min_le_right (u-r) (4.6:ℝ)]⟩
  have hD : 1.5+e ≤ u-r := by unfold e;linarith only [min_le_left (u-r) (4.6:ℝ)]
  have hg := (Remote.canonical_policy ht).recv
  have hB := p.hs
  refine ⟨?_,?_,?_⟩
  · intro hx
    obtain ⟨ℓ,θ,c,hl,hu,hw,hs⟩ := way_interval hrow hx
    exact (hs e he.1).trans (first_travel (post_cont _) (post_mono _) (by positivity)
      hg ho hp hr hl hu hD hw)
  · intro hx
    have hn : 0 < d := lt_of_lt_of_le (by norm_num) hx.1
    rcases le_total d 1.55 with h|h
    · obtain ⟨ℓ,θ,c,hl,hu,hw,hs⟩ := way_second hrow (d:=d) ⟨hx.1,h⟩
      exact (hs e he.1).trans (second_travel (post_cont _) (post_mono _) (by positivity)
        hg ho hp hr hn hl hu hD hw)
    obtain ⟨l,w,hi,ha⟩ := edge_a (d:=d) ⟨h,hx.2⟩
    have hj : (ρ=0.24 ∧ L=4.35) ∨ (ρ=0.27 ∧ L=3.32) := by
      rcases hrow with h|h
      · exact .inl ⟨h.1,h.2.2.1⟩
      exact .inr ⟨h.1,h.2.2.1⟩
    have ht' := path_arc ha (post_cont _) (by positivity) hg hi hj hr hp hD hn
    change L+0.65*e ≤ s
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left he.1 (by norm_num))) ht'.le
  intro hx
  rcases le_total d 5.4 with h|h
  · obtain ⟨l,w,hi,ha⟩ := edge_b (d:=d) ⟨hx,h⟩
    have hj : (ρ=0.24 ∧ J=3.34) ∨ (ρ=0.27 ∧ J=2.96) := by
      rcases hrow with h|h
      · exact .inl ⟨h.1,h.2.2.2⟩
      exact .inr ⟨h.1,h.2.2.2⟩
    have ht' := path_arc ha (post_cont _) (by positivity) hg hi hj hr hp hD (by linarith only [hx])
    change J+0.8*e ≤ s
    exact le_trans (add_le_add le_rfl (mul_le_of_le_one_left he.1 (by norm_num))) ht'.le
  have hmax : ρ ≤ 0.27 ∧ J ≤ 3.34 := by
    rcases hrow with ⟨rfl,_,_,rfl⟩|⟨rfl,_,_,rfl⟩ <;> norm_num
  exact le_trans (add_le_add_left hmax.2 _) (far_travel hp (hr.trans hmax.1) h hD he.1)

end Wits.Gaussian.Local.Low.Probe
