/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main82Branches

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T h : ℝ → ℝ} {u v l r : ℝ}

/-- A chain between the two outer switches. In both alternatives every
branch and every pair of adjacent branch means is accounted for. -/
def Chain (p : Parameters) (S T : ℝ → ℝ) (u v l r : ℝ) : Prop :=
  FullArc p S T u v 4.85 8.15 ∧ FullArc p S T l r 4.85 8.15 ∧
  4.2 ≤ T u - leftSignal T u ∧ 4.2 ≤ T r - leftSignal T r ∧
  ((CutSet p S u r = {u,v,l,r} ∧
    FullArc p S T v l 5.4 8 ∧
    JointMean p S T u v l ∧ JointMean p S T v l r) ∨
   ∃ q ∈ Ioo (-1.3:ℝ) 1.3, CutSet p S u r = {u,v,q,l,r} ∧
    FullArc p S T v q 5.4 8 ∧ FullArc p S T q l 5.4 8 ∧
    JointMean p S T u v q ∧ JointMean p S T v q l ∧ JointMean p S T q l r)

theorem chain_of_adaptive (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (w : Adaptive p S T u v l r) : Chain p S T u v l r := by
  have L := w.leftWing
  have Rw := w.rightWing
  have huv : u < v := by linarith only [L.spacing.1]
  have hlr : l < r := by linarith only [Rw.spacing.1]
  have hvl := w.innerLeft.2.trans w.innerRight.1
  obtain ⟨iu,iv⟩ := window_cuts L
  obtain ⟨il,ir⟩ := window_cuts Rw
  have jv : ∀ V, V =ᵐ[p.source] S → EssentialJump V v 5.843 :=
    fun V hV => (L.atEnds V hV).2
  have jl : ∀ V, V =ᵐ[p.source] S → EssentialJump V l 5.843 :=
    fun V hV => (Rw.atEnds V hV).1
  have A := full_arc ht he w le_rfl (hvl.trans hlr).le (by norm_num) L.spacing iu iv L.noInteriorJump
  have B := full_arc ht he w (huv.trans hvl).le le_rfl (by norm_num) Rw.spacing il ir Rw.noInteriorJump
  refine ⟨A,B,?_,?_,?_⟩
  · exact height_of_witnesses ((side_limits_iff ht he).mpr ⟨rfl,rfl⟩)
      (fun V hV => (L.atEnds V hV).1)
  · exact height_of_witnesses ((side_limits_iff ht he).mpr ⟨rfl,rfl⟩)
      (fun V hV => (Rw.atEnds V hV).2)
  rcases w.center with ⟨hs,hn⟩ | ⟨q,hq,h₁,h₂,jq,honly⟩
  · have M := full_arc ht he w huv.le hlr.le (by norm_num) hs iv il hn
    refine Or.inl ⟨?_,M,joint_mean ht he A M jv,joint_mean ht he M B jl⟩
    ext z
    have hz : ¬(z ∈ Ioo v l ∧ Irremovable p S z) := fun e => hn z e.1 e.2
    rw [bracketed L Rw hvl]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,hz,or_false]
  have hvq : v < q := by linarith only [h₁.1]
  have hql : q < l := by linarith only [h₂.1]
  have iq : Irremovable p S q := fun V hV => (jq V hV).1
  have M := full_arc ht he w huv.le (hql.trans hlr).le (by norm_num) h₁ iv iq
    (fun z hz hi => hz.2.ne ((honly z ⟨hz.1,hz.2.trans hql⟩).mp hi))
  have N := full_arc ht he w (huv.trans hvq).le hlr.le (by norm_num) h₂ iq il
    (fun z hz hi => hz.1.ne' ((honly z ⟨hvq.trans hz.1,hz.2⟩).mp hi))
  refine Or.inr ⟨q,hq,?_,M,N,joint_mean ht he A M jv,joint_mean ht he M N jq,joint_mean ht he N B jl⟩
  ext z
  have hz : z ∈ Ioo v l ∧ Irremovable p S z ↔ z=q := by
    constructor
    · exact fun e => (honly z e.1).mp e.2
    rintro rfl
    exact ⟨⟨hvq,hql⟩,iq⟩
  rw [bracketed L Rw hvl,hz]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

/-- No symmetry, branch count, or localization is assumed. -/
theorem every_optimal_full_arcs
    (ha : Admissible classical.source S h) (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∃ u v l r, u ∈ Ioo (-15.372:ℝ) (-6.15) ∧ v ∈ Ioo (-8.522:ℝ) 0 ∧
        l ∈ Ioo (0:ℝ) 8.522 ∧ r ∈ Ioo (6.15:ℝ) 15.372 ∧ Chain classical S T u v l r := by
  have hk : classical.k=0.2 := by norm_num [classical]
  have hp : classical.σ=5 := by norm_num [classical]
  obtain ⟨T,ht,he,hh,u,v,l,r,w⟩ := adaptive_of_packets hk (every_optimal_central ha ho hk hp).1
  exact ⟨T,ht,he,hh,u,v,l,r,w.outerLeft,w.innerLeft,w.innerRight,w.outerRight,
    chain_of_adaptive ht he w⟩

end Wits.Gaussian.V14.Staircase.Central77
