/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main84Both

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U h : ℝ → ℝ} {u v l r A B x : ℝ}

/-- Bounds in the original source coordinate. A and B are the positive
distances of the next centers on the left and right from zero. -/
structure Extended (p : Parameters) (S T : ℝ → ℝ) (u r A B : ℝ) : Prop where
  left_range : A ∈ Ioo (8.60:ℝ) 19.522
  right_range : B ∈ Ioo (8.60:ℝ) 19.522
  left_span : u+A ∈ Ioo (0.45:ℝ) 6.15
  right_span : B-r ∈ Ioo (0.45:ℝ) 6.15
  left_growth : ∀ z ∈ Ioo (-A) u, -A < T z ∧ T z < -A + 0.972
  right_growth : ∀ z ∈ Ioo r B, B-0.972 < T z ∧ T z < B
  smooth : ∀ z ∈ Ioo (-A) B, ¬ Irremovable p S z → SmoothRise T z
  cuts : ∀ z ∈ Ioo (-A) B, Irremovable p S z ↔ z ∈ CutSet p S u r
  window : CutSet p S (-8.6) 8.6 = Icc (-8.6:ℝ) 8.6 ∩ CutSet p S u r
  padding : CutSet p S (u-0.45) (r+0.45) = CutSet p S u r

theorem extend_contacts (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hf : U =ᵐ[p.source] Remote.flipLaw T) (w : Adaptive p S T u v l r)
    (L : Contact U (-u) A) (R' : Contact T r B) : Extended p S T u r A B := by
  have hl : ∀ z ∈ Ioo (-A) u, SmoothRise T z ∧ -A < T z ∧ T z < -A+0.972 := by
    intro z hz
    have hx : -z ∈ Ioo (-u) A := ⟨neg_lt_neg hz.2,by linarith only [hz.1]⟩
    obtain ⟨hs,eq⟩ := rise_reflected ht hf L.rise hx
    obtain ⟨h₁,h₂⟩ := L.growth _ hx
    exact ⟨hs,by linarith only [eq,h₂],by linarith only [eq,h₁,L.drift.2]⟩
  have hcut : ∀ z ∈ Ioo (-A) B, Irremovable p S z ↔ z ∈ CutSet p S u r := by
    intro z hz
    refine ⟨fun hi => ⟨⟨?_,?_⟩,hi⟩, fun e => e.2⟩
    · exact le_of_not_gt fun h => hi T he.symm (hl z ⟨hz.1,h⟩).1.1.continuousAt
    exact le_of_not_gt fun h => hi T he.symm (R'.rise z ⟨h,hz.2⟩).1.continuousAt
  refine ⟨L.fixed_range,R'.fixed_range,⟨by linarith only [L.length.1],by linarith only [L.length.2]⟩,
    R'.length,fun z hz => (hl z hz).2,?_,?_,hcut,?_,?_⟩
  · intro z hz
    exact ⟨by linarith only [(R'.growth z hz).1,R'.drift.2],(R'.growth z hz).2⟩
  · intro z hz hn
    rcases lt_trichotomy z u with h|h|h
    · exact (hl z ⟨hz.1,h⟩).1
    · exact (hn (h.symm ▸ (window_cuts w.leftWing).1)).elim
    rcases lt_trichotomy z r with h'|h'|h'
    · have h₀ := w.smooth z ⟨h,h'⟩ hn
      exact ⟨h₀.1,h₀.2.1⟩
    · exact (hn (h'.symm ▸ (window_cuts w.rightWing).2)).elim
    exact R'.rise z ⟨h',hz.2⟩
  · ext z
    change z ∈ Icc (-8.6:ℝ) 8.6 ∧ Irremovable p S z ↔
      z ∈ Icc (-8.6:ℝ) 8.6 ∧ z ∈ CutSet p S u r
    exact and_congr_right fun hw => hcut z
      ⟨by linarith only [L.fixed_range.1,hw.1],by linarith only [R'.fixed_range.1,hw.2]⟩
  ext z
  constructor
  · intro e
    exact (hcut z ⟨by linarith only [L.length.1,e.1.1],by linarith only [R'.length.1,e.1.2]⟩).mp e.2
  intro e
  exact ⟨⟨by linarith only [e.1.1],by linarith only [e.1.2]⟩,e.2⟩

end Wits.Gaussian.V14.Staircase.Central77
