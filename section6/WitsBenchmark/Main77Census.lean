/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main77Core

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S : ℝ → ℝ} {u v l r a b z : ℝ}

/-- A closed interval, including switches exactly on its boundary. -/
def CutSet (p : Parameters) (S : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x | x ∈ Icc a b ∧ Irremovable p S x}

theorem window_cuts (hw : AdjacentWindow p S u v a b) :
    Irremovable p S u ∧ Irremovable p S v :=
  ⟨fun V hv => (hw.atEnds V hv).1.1,fun V hv => (hw.atEnds V hv).2.1⟩

theorem bracketed (h1 : AdjacentWindow p S u v 4.2 5.843)
    (h2 : AdjacentWindow p S l r 5.843 4.2) (hvl : v < l) :
    z ∈ CutSet p S u r ↔ z = u ∨ z = v ∨ z = l ∨ z = r ∨
      z ∈ Ioo v l ∧ Irremovable p S z := by
  have huv : u < v := by linarith only [h1.spacing.1]
  have hlr : l < r := by linarith only [h2.spacing.1]
  constructor
  · rintro ⟨⟨huz,hzr⟩,hi⟩
    rcases huz.eq_or_lt with he|hu
    · exact Or.inl he.symm
    right
    rcases lt_trichotomy z v with hz|he|hz
    · exact (h1.noInteriorJump z ⟨hu,hz⟩ hi).elim
    · exact Or.inl he
    right
    rcases lt_trichotomy z l with hh|he|hh
    · exact Or.inr (Or.inr ⟨⟨hz,hh⟩,hi⟩)
    · exact Or.inl he
    right
    rcases hzr.eq_or_lt with he|hr
    · exact Or.inl he
    exact (h2.noInteriorJump z ⟨hh,hr⟩ hi).elim
  rintro (rfl|rfl|rfl|rfl|⟨hz,hi⟩)
  · exact ⟨⟨le_rfl,(huv.trans (hvl.trans hlr)).le⟩,(window_cuts h1).1⟩
  · exact ⟨⟨huv.le,(hvl.trans hlr).le⟩,(window_cuts h1).2⟩
  · exact ⟨⟨(huv.trans hvl).le,hlr.le⟩,(window_cuts h2).1⟩
  · exact ⟨⟨(huv.trans (hvl.trans hlr)).le,le_rfl⟩,(window_cuts h2).2⟩
  exact ⟨⟨(huv.trans hz.1).le,(hz.2.trans hlr).le⟩,hi⟩

def ClosedCensus (p : Parameters) (S : ℝ → ℝ) : Prop :=
  ∃ u v l r : ℝ, u ∈ Ioo (-15.372:ℝ) (-6.15) ∧ v ∈ Ioo (-8.522:ℝ) 0 ∧
    l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧ u < v ∧ l < r ∧
    AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 ∧
    ((CutSet p S u r = {u,v,l,r} ∧ l-v ∈ Ioo (5.4:ℝ) 8) ∨
    ∃ q ∈ Ioo (-1.3:ℝ) 1.3, q-v ∈ Ioo (5.4:ℝ) 8 ∧ l-q ∈ Ioo (5.4:ℝ) 8 ∧
      (∀ V, V =ᵐ[p.source] S → EssentialJump V q 5.843) ∧
      CutSet p S u r = {u,v,q,l,r})

theorem closed_census (hw : CentralBlock p S) : ClosedCensus p S := by
  obtain ⟨u,v,l,r,hu,hv,hl,hr,h1,h2,hc⟩ := hw
  have hvl := hv.2.trans hl.1
  refine ⟨u,v,l,r,hu,hv,hl,hr,by linarith only [h1.spacing.1],
    by linarith only [h2.spacing.1],h1,h2,?_⟩
  rcases hc with ⟨hg,hn⟩|⟨q,hq,hv',hl',hj,hn⟩
  · left
    refine ⟨?_,hg⟩
    ext z
    have hnot : ¬(z ∈ Ioo v l ∧ Irremovable p S z) := fun h => hn z h.1 h.2
    rw [bracketed h1 h2 hvl]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,hnot,or_false]
  right
  refine ⟨q,hq,hv',hl',hj,?_⟩
  ext z
  have he : z ∈ Ioo v l ∧ Irremovable p S z ↔ z=q := by
    constructor
    · exact fun h => (hn z h.1).mp h.2
    rintro rfl
    exact ⟨⟨by linarith only [hv'.1],by linarith only [hl'.1]⟩,
      fun V hV => (hj V hV).1⟩
  rw [bracketed h1 h2 hvl,he]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

end Wits.Gaussian.V14.Staircase.Central77
