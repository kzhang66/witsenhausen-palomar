/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main77Arcs_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ}

def JumpBounds (p : Parameters) (S T : ℝ → ℝ) (a b r : ℝ) : Prop :=
  2.7 < r-a ∧ 2.7 < b-r ∧ 5.843 < T r-leftSignal T r ∧
    Irremovable p S r ∧ ∀ V, V =ᵐ[p.source] S → EssentialJump V r 5.843

def MiddleBounds (p : Parameters) (S T f : ℝ → ℝ) : Prop :=
  (∀ a, Center f a → |a| ≤ 4 →
    ∃ x l y r, Junction f x a l ∧ Junction f a y r ∧ 5 < r-l ∧ r-l < 8 ∧
      CentralArc S T f l a r p) ∧
  (∀ a b r, Junction f a b r → |a| ≤ 4 → |b| ≤ 4 → JumpBounds p S T a b r) ∧
  (∃ c a b l r, |c| ≤ 4 ∧ Junction f c a l ∧ Geo.Exterior f T a b r ∧
    JumpBounds p S T c a l ∧ 4.85 < r-l ∧ r-l < 8.15 ∧ CentralArc S T f l a r p)

theorem middle_of_packet (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T) :
    MiddleBounds p S T (R (p.fit T)) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha ha'
    obtain ⟨x,l,y,r,hj,hj',hr⟩ := hc.1 a ha ha'
    have ha₀ : a < r := by linarith only [hj'.left.1]
    refine ⟨x,l,y,r,hj,hj',by linarith only [hj.right.1,hj'.left.1],
      by linarith only [hj.right.2,hj'.left.2],arc_of_junction ht hk he hj hr ha₀ hj'.lower ?_⟩
    intro z hz
    exact (hj'.unique z ⟨hz.1,hz.2.trans hj'.cut.2⟩).mp
  · intro a b r hj ha hb
    exact true_height ht hk he hj (hc.2.1 a b r hj ha hb)
  obtain ⟨c,a,b,_,l,r,hc',hj,hb,_,hr,hs⟩ := hc.2.2
  have ha₀ : a < r := by linarith only [hb.distance.1]
  refine ⟨c,a,b,l,r,hc',hj,hb,true_height ht hk he hj hs,
    by linarith only [hs.2.2,hb.distance.1],by linarith only [hj.right.2,hb.distance.2],
    arc_of_junction ht hk he hj hr ha₀ hb.outgoing ?_⟩
  intro z hz
  exact (hb.unique z ⟨hz.1,hz.2.trans (by linarith only [hb.spacing.1,hb.distance.2])⟩).mp

end Wits.Gaussian.V14.Staircase.Central77
