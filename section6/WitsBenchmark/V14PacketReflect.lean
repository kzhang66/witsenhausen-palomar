/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PacketNeighbors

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
theorem center_reflected (f : ℝ → ℝ) (a : ℝ) :
    Center (fun x => f (-x)) a ↔ Center f (-a) := by
  simp only [Center,deriv_comp_neg,neg_eq_zero]

theorem next_reflected (hn : Next (fun x => f (-x)) a b) :
    Next f (-b) (-a) := by
  refine ⟨(center_reflected _ _).mp hn.2.1,(center_reflected _ _).mp hn.1,
    neg_lt_neg hn.2.2.1,?_⟩
  intro x hx h
  by_contra! he
  have hc := (center_reflected f (-x)).mpr (by simpa only [neg_neg] using hx)
  have hh := hn.2.2.2 _ hc (by linarith)
  linarith

theorem side_core (h : Geo.Side f T) :
    ∃ c d, Next f c d ∧ |c| ≤ 4 ∧ 4 < d := by
  obtain ⟨c,d,r,b,hn,hh,_,he,_⟩ := h.2
  have ha := he.start.1
  have hp := (h.1 c d hn hh (by linarith)).1.2.2.2
  exact ⟨c,d,hn,abs_le.mpr ⟨by linarith,hh⟩,ha⟩

theorem core_neighbors (hc : InteriorList f) (ha : Center f a) (hw : |a| ≤ 4)
    (hr : Geo.Side f T) (hl : Geo.Side (fun x => f (-x)) U) :
    ∃ x y, Next f x a ∧ Next f a y := by
  obtain ⟨c₁,d₁,h₁,hc₁,hd₁⟩ := side_core hl
  obtain ⟨c₂,d₂,h₂,hc₂,hd₂⟩ := side_core hr
  obtain ⟨x,hx⟩ := previous hc ha hw (next_reflected h₁)
    (neg_lt_neg hd₁) (neg_le_neg (abs_le.mp hc₁).2)
  obtain ⟨y,hy⟩ := following hc ha hw h₂ (abs_le.mp hc₂).2 hd₂
  exact ⟨x,y,hx,hy⟩
end Wits.Gaussian.V14.PacketEstimate
