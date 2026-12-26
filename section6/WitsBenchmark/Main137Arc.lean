/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main131Rays_T
public import WitsBenchmark.Main125Frame

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
open Geo.OuterTrial.FineGate Saving.Near
set_option maxHeartbeats 7000000
set_option maxRecDepth 48000
set_option autoImplicit false
set_option Elab.async false
variable {S T U : ℝ → ℝ} {a b l r u v A B z : ℝ}

/-- At the actual exterior anchor there is no further cut up to the
anchor plus 2.30. This includes the endpoint and is uniform in the
representative of the optimal law. -/
theorem beyond137 (ht : T ∈ classical.canonical)
    (he : S =ᵐ[classical.source] T) (hp : Passage classical T)
    (ha : Anchor95 T (R (classical.fit T)) a b r)
    (hz : Irremovable classical S z) (hr : r < z) :
    b + 2.30 < z ∧ r + 4.20 < z := by
  obtain ⟨x,c,d,i,j,hx,hj,e,_,hs,hen,hb,_,⟨n,_,t,w,hd⟩,_⟩ := hp
  obtain ⟨_,hbd,hrj⟩ := anchor95_unique ha (anchor95_of_junction hx hj e)
  subst b
  subst r
  have hij : 5.15 < j-i := by linarith only [hs.2.2,hen.1.1]
  have hjd : j+1.9 < d := by linarith only [hen.2.2.2.2.2.2.1.1]
  have pair := (two_cuts95 ht he hj e hs).1
  have exclude (y : ℝ) (hy : j < y) (hy' : y ≤ d) :
      ¬ Irremovable classical S y := by
    intro h
    have hxy : x ≤ y := (hj.pair.2.2.1.trans
      (show c < j by linarith only [e.distance.1])).le.trans hy.le
    have hyc : y ∈ CutSet classical S x d := ⟨⟨hxy,hy'⟩,h⟩
    rw [pair,Set.mem_insert_iff,Set.mem_singleton_iff] at hyc
    rcases hyc with g|g <;> linarith only [hij,hy,g]
  have hdz : d ≤ z := le_of_not_gt (fun h => exclude z hr h.le hz)
  have hcut := exclude d (by linarith only [hjd]) le_rfl
  have step : d + 2.30 < z := by
    rcases le_or_gt z t with q|q
    · exact ((chain_margins131 ht he w hcut).1 z ⟨⟨hdz,q⟩,hz⟩).1
    linarith only [e.start.2,e.spacing.2,hd,q]
  exact ⟨step,by linarith only [hjd,step]⟩

/-- Identification on both sides uses the reflected canonical version
only to bound the left edge. The two wings can have different widths. -/
theorem enclosed137 (ht : T ∈ classical.canonical)
    (he : S =ᵐ[classical.source] T) (hu : U ∈ classical.canonical)
    (hf : U =ᵐ[classical.source] Remote.flipLaw T)
    (hleft : Front125 U (-v) (-u) A) (hright : Front125 T l r B)
    (pass : ∀ V ∈ classical.canonical, Passage classical V) :
    CutSet classical S (-(A+2.30)) (B+2.30) ⊆ CutSet classical S u r := by
  obtain ⟨a,ha,_⟩ := hleft.1
  obtain ⟨c,hc,_⟩ := hright.1
  have he' := (reflected_ae he).trans hf.symm
  intro y hy
  refine ⟨⟨le_of_not_gt ?_,le_of_not_gt ?_⟩,hy.2⟩
  · intro h
    have p := (beyond137 hu he' (pass U hu) ha (reverse_irremovable hy.2) (neg_lt_neg h)).1
    linarith only [p,hy.1.1]
  intro h
  exact (not_lt_of_ge hy.1.2) (beyond137 ht he (pass T ht) hc hy.2 h).1

end Wits.Gaussian.V14.Staircase.Central77
