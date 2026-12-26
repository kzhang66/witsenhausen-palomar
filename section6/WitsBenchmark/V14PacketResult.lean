/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PacketCentral_T

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.PacketEstimate
open Parameters Local Local.Low Local.Scatter Local.Scatter.Narrow Trace TableBound
set_option maxHeartbeats 3500000
set_option maxRecDepth 6800
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ}
variable {p : Parameters} {T f : ℝ → ℝ} {a b d e k l m n r t u v w x y z : ℝ}

open Geo
variable {U : ℝ → ℝ}

def MainAndOuter (f T : ℝ → ℝ) : Prop :=
  (∀ a, Center f a → |a| ≤ 4 →
    ∃ x l y r, Junction f x a l ∧ Junction f a y r ∧ Regular f a l r) ∧
  (∀ a b r, Junction f a b r → |a| ≤ 4 → |b| ≤ 4 → Separated f a b r) ∧
  (∃ c a b l r y, |c| ≤ 4 ∧ Junction f c a r ∧ Geo.Exterior f T a b y ∧
     Regular f c l r ∧ Regular f a r y ∧ Separated f c a r)

theorem theorem_side (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hc : InteriorList (R (p.fit T))) (hr : Geo.Side (R (p.fit T)) T)
    (hl : Geo.Side (fun x => R (p.fit T) (-x)) U) :
    MainAndOuter (R (p.fit T)) T := by
  refine ⟨?_,?_,?_⟩
  · intro a ha hw
    obtain ⟨x,l,y,r,h₁,h₂,h₃⟩ := all_middle hc hr hl ha hw
    exact ⟨x,l,y,r,h₁,h₂,regular_of_piece ht hp hk h₃⟩
  · intro a b r hj ha hb
    obtain ⟨_,_,_,_,h₁,_⟩ := centered_junction hc hj.pair.1 ha hr hl
    obtain ⟨_,_,_,_,_,h₂⟩ := centered_junction hc hj.pair.2.1 hb hr hl
    exact (lemma_S4_3 ht hp hk (central_full ha h₁ hj)).2 _ _
      (central_full hb hj h₂) hj.close.2.2.1.le
  obtain ⟨c,a,b,l,r,y,hw,hj,he,h₁,h₂⟩ := adjacent_full ht hk hc hr hl
  exact ⟨c,a,b,l,r,y,hw,hj,he,regular_of_piece ht hp hk h₁,
    regular_of_piece ht hp hk h₂,(lemma_S4_3 ht hp hk h₁).2 _ _ h₂ hj.close.2.2.1.le⟩

theorem interior_reflected (hc : InteriorList f) : InteriorList (fun x => f (-x)) := by
  obtain ⟨C,hC⟩ := hc
  refine ⟨C.image (fun x => -x),?_⟩
  intro x
  rw [Finset.mem_image,center_reflected]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [neg_neg,abs_neg]
    exact (hC y).mp hy
  rintro ⟨hy,hx⟩
  exact ⟨-x,(hC _).mpr ⟨hy,by rwa [abs_neg]⟩,neg_neg _⟩

theorem two_sided (ht : T ∈ p.canonical) (hu : U ∈ p.canonical)
    (hp : p.σ=5) (hk : p.k^2=0.04) (hc : InteriorList (R (p.fit T)))
    (he : R (p.fit U) = (fun x => R (p.fit T) (-x)))
    (hr : Geo.Side (R (p.fit T)) T) (hl : Geo.Side (R (p.fit U)) U) :
    MainAndOuter (R (p.fit T)) T ∧ MainAndOuter (R (p.fit U)) U := by
  refine ⟨theorem_side ht hp hk hc hr (U := U) (he ▸ hl),?_⟩
  apply theorem_side hu hp hk _ hl (U := T)
  · rw [he]
    simpa only [neg_neg] using hr
  · rw [he]
    exact interior_reflected hc
end Wits.Gaussian.V14.PacketEstimate
