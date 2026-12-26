/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PacketJoin
public import WitsBenchmark.PracPocketFinal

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

theorem portion_of_junctions (h₁ : Junction f x a l) (h₂ : Junction f a y r) :
    Portion f a l r := by
  obtain ⟨h,hc,hf,hl,hr⟩ := glue h₂.pair.1 h₂.close.1 h₁.right
    (show r-a ∈ Ioo (2.15:ℝ) 4.15 from
      ⟨by linarith only [h₂.left.1],by linarith only [h₂.left.2]⟩) h₁.higher h₂.lower
  exact ⟨hc,hf,h,hl,hr⟩

theorem middle (ha : |a| ≤ 4) (h₁ : Junction f x a l) (h₂ : Junction f a y r) :
    Middle f a l r := by
  exact middle_of_adjacent (portion_of_junctions h₁ h₂) ha h₁.right.1.le h₂.left.1.le
    h₁.close.2.2.1.le h₂.close.2.2.1.le
    (h₁.lower _ (right_mem_Icc.mpr h₁.cut.1)) (h₂.higher _ (left_mem_Icc.mpr h₂.cut.2))

theorem central_full (ha : |a| ≤ 4) (h₁ : Junction f x a l) (h₂ : Junction f a y r) :
    FullPiece f a l r :=
  ⟨portion_of_junctions h₁ h₂,Or.inl (middle ha h₁ h₂)⟩

theorem exterior_full (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hc : Middle (R (p.fit T)) x y l) (hj : Junction (R (p.fit T)) x a l)
    (he : Geo.Exterior (R (p.fit T)) T a b r) : FullPiece (R (p.fit T)) a l r := by
  obtain ⟨h,h₁,h₂,hl,hr⟩ := glue hj.pair.2.1 hj.close.2.1 hj.right he.distance
    hj.higher he.outgoing
  have hex : Exit (R (p.fit T)) r a 1 := by
    refine ⟨T r,actual_opt ht hk r,by linarith only [he.displacement.1],?_⟩
    rw [he.left,one_mul]
    linarith only [he.jump]
  exact ⟨⟨h₁,h₂,h,hl,hr⟩,Or.inr (Or.inl
    ⟨⟨he.start.1.le,by linarith only [he.start.2]⟩,
      by linarith only [hj.right.1],by linarith only [he.distance.1],hex,
      x,y,hc,hj.close.2.2.1.le⟩)⟩

theorem all_middle (hc : InteriorList f) (hr : Geo.Side f T)
    (hl : Geo.Side (fun x => f (-x)) U) (ha : Center f a) (hw : |a| ≤ 4) :
    ∃ x l y r, Junction f x a l ∧ Junction f a y r ∧ FullPiece f a l r := by
  obtain ⟨x,l,y,r,h₁,h₂⟩ := centered_junction hc ha hw hr hl
  exact ⟨x,l,y,r,h₁,h₂,central_full hw h₁ h₂⟩

theorem adjacent_full (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hc : InteriorList (R (p.fit T))) (hr : Geo.Side (R (p.fit T)) T)
    (hl : Geo.Side (fun x => R (p.fit T) (-x)) U) :
    let f := R (p.fit T)
    ∃ c a b l r y, |c| ≤ 4 ∧ Junction f c a r ∧ Geo.Exterior f T a b y ∧
      FullPiece f c l r ∧ FullPiece f a r y := by
  obtain ⟨c,a,y,b,hn,hd,_,he,_⟩ := hr.2
  have ha := he.start.1
  obtain ⟨r,hj⟩ := junction hr hn hd (by linarith)
  have hw : |c| ≤ 4 := abs_le.mpr ⟨by linarith only [hj.close.2.2.2,ha],hd⟩
  obtain ⟨d,l,_,_,hh,_⟩ := centered_junction hc hn.1 hw hr hl
  exact ⟨c,a,b,l,r,y,hw,hj,he,central_full hw hh hj,
    exterior_full ht hk (middle hw hh hj) hj he⟩
end Wits.Gaussian.V14.PacketEstimate
