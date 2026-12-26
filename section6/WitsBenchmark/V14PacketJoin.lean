/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PacketReflect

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

structure Junction (f : ℝ → ℝ) (a b r : ℝ) : Prop where
  pair : Next f a b
  close : NearPair f a b
  cut : r ∈ Icc a b
  left : r-a ∈ Ioo (2.5:ℝ) 4
  right : b-r ∈ Ioo (2.5:ℝ) 4
  count : ExactlyTwo f a b r
  unique : ∀ x ∈ Icc a b, Tie f x ↔ x=r
  lower : ∀ x ∈ Icc a r, BranchData f a x
  higher : ∀ x ∈ Icc r b, BranchData f b x

theorem junction (hr : Geo.Side f T) (hn : Next f a b) (ha : a ≤ 4) (hb : -4 ≤ b) :
    ∃ r, Junction f a b r := by
  obtain ⟨hc,_,r,ht,h1,h2,h3,h4,h5,_,h6,_⟩ := hr.1 a b hn ha hb
  exact ⟨r,hn,hc,ht,h1,h2,h3,h4,h5,h6⟩

theorem glue (hc : Center f a) (hf : f a < 0.16) (hl : a-l ∈ Ioo (2.5:ℝ) 4)
    (hr : r-a ∈ Ioo (2.15:ℝ) 4.15) (h1 : ∀ x ∈ Icc l a, BranchData f a x)
    (h2 : ∀ x ∈ Icc a r, BranchData f a x) :
    a ∈ Ioo l r ∧ Center f a ∧ f a < 0.16 ∧
    (∀ x ∈ Icc l r, |x-a| ≤ 4.15) ∧
    ∀ x ∈ Icc l r, ∃ u, Opt 0.04 f x u ∧ u ∈ basin f a := by
  refine ⟨⟨by linarith [hl.1],by linarith [hr.1]⟩,hc,hf,?_,?_⟩
  · intro x hx
    exact abs_le.mpr ⟨by linarith [hl.2,hx.1],by linarith [hr.2,hx.2]⟩
  intro x hx
  have h : BranchData f a x := (le_total x a).elim (fun hh => h1 _ ⟨hx.1,hh⟩)
    (fun hh => h2 _ ⟨hh,hx.2⟩)
  exact ⟨_,h.1,h.2.1⟩

theorem centered_junction {U : ℝ → ℝ} (hc : InteriorList f)
    (ha : Center f a) (hw : |a| ≤ 4) (hr : Geo.Side f T) (hl : Geo.Side (fun x => f (-x)) U) :
    ∃ x l y r, Junction f x a l ∧ Junction f a y r := by
  obtain ⟨x,y,hx,hy⟩ := core_neighbors hc ha hw hr hl
  obtain ⟨h₁,h₂⟩ := abs_le.mp hw
  obtain ⟨l,hL⟩ := junction hr hx (hx.2.2.1.le.trans h₂) h₁
  obtain ⟨r,hR⟩ := junction hr hy h₂ (h₁.trans hy.2.2.1.le)
  exact ⟨x,l,y,r,hL,hR⟩
end Wits.Gaussian.V14.PacketEstimate
