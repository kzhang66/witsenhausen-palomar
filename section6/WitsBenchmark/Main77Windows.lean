/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main77Middle
public import WitsBenchmark.Main77Arcs_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T U : ℝ → ℝ}

/-- A full branch and its bounding switches, stated on the original probability space. -/
structure AdjacentWindow (p : Parameters) (S : ℝ → ℝ) (l r g₁ g₂ : ℝ) : Prop where
  spacing : r-l ∈ Ioo (4.85:ℝ) 8.15
  atEnds : ∀ V, V =ᵐ[p.source] S → EssentialJump V l g₁ ∧ EssentialJump V r g₂
  noInteriorJump : ∀ x ∈ Ioo l r, ¬ Irremovable p S x

theorem right_window (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (hm : MiddleBounds p S T (R (p.fit T))) :
    ∃ l r : ℝ, l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧
      AdjacentWindow p S l r 5.843 4.2 := by
  obtain ⟨c,a,b,l,r,_,hj,hb,hsep,hd,hD,ha⟩ := hm.2.2
  have hl : 0 < l := by linarith only [hj.right.2,hb.start.1]
  have hu : l < 8.522 := by linarith only [hsep.2.1,hb.start.2]
  have hv : 6.15 < r := by linarith only [hb.start.1,hb.distance.1]
  have hw : r < 15.372 := by linarith only [hb.start.2,hb.distance.2]
  refine ⟨l,r,⟨hl,hu⟩,⟨hv,hw⟩,⟨hd,hD⟩,?_,?_⟩
  · intro V hV
    exact ⟨hsep.2.2.2.2 V hV, transfer_jump ht (hV.trans he) (by norm_num) (by linarith only [hb.jump])⟩
  exact fun x hx => (ha.interior x hx).2.1

theorem reverse_window {l r a b : ℝ} (hw : AdjacentWindow p (Remote.flipLaw S) l r a b) :
    AdjacentWindow p S (-r) (-l) b a := by
  refine ⟨⟨by linarith only [hw.spacing.1],by linarith only [hw.spacing.2]⟩,?_,?_⟩
  · intro V hV
    obtain ⟨h1,h2⟩ := hw.atEnds _ (reflected_ae hV)
    exact ⟨reflected_jump h2,reflected_jump h1⟩
  intro x hx hj
  apply hw.noInteriorJump (-x) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  intro V hV hc
  have e : Remote.flipLaw (Remote.flipLaw S) = S := by
    funext z
    simp only [Remote.flipLaw,neg_neg]
  have he := reflected_ae hV
  rw [e] at he
  apply hj _ he
  have hn : ContinuousAt (fun t : ℝ => -t) x := continuousAt_id.neg
  exact (hc.comp hn).neg

theorem windows_of_packets (ht : T ∈ p.canonical) (hu : U ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (he' : Remote.flipLaw S =ᵐ[p.source] U)
    (hc : MainAndOuter (R (p.fit T)) T) (hc' : MainAndOuter (R (p.fit U)) U) :
    ∃ u v l r : ℝ, u ∈ Ioo (-15.372:ℝ) (-6.15) ∧ v ∈ Ioo (-8.522:ℝ) 0 ∧
      l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧
      AdjacentWindow p S u v 4.2 5.843 ∧ AdjacentWindow p S l r 5.843 4.2 := by
  obtain ⟨l,r,hl,hr,hR⟩ := right_window ht he (middle_of_packet ht hk he hc)
  obtain ⟨v,u,hv,hu',hL⟩ := right_window hu he' (middle_of_packet hu hk he' hc')
  exact ⟨-u,-v,l,r,⟨by linarith only [hu'.2],by linarith only [hu'.1]⟩,
    ⟨by linarith only [hv.2],by linarith only [hv.1]⟩,hl,hr,reverse_window hL,hR⟩

end Wits.Gaussian.V14.Staircase.Central77
