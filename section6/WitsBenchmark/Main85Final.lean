/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main85Pair

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3600000
set_option autoImplicit false
set_option Elab.async false
variable {S h : ℝ → ℝ}

theorem inner_cut (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ t ∈ Ioo (-4:ℝ) 4, Irremovable classical S t := by
  obtain ⟨_,_,_,_,u,v,l,r,_,hv,hl,_,w⟩ := every_optimal_full_arcs ha ho
  rcases w.2.2.2.2 with ⟨_,m,_⟩ | ⟨q,hq,_,m,_⟩
  · rcases lt_or_ge (-4:ℝ) v with h|h
    · exact ⟨v,⟨h,by linarith only [hv.2]⟩,m.left⟩
    exact ⟨l,⟨by linarith only [hl.1],by linarith only [h,m.spacing.2]⟩,m.right⟩
  exact ⟨q,⟨by linarith only [hq.1],by linarith only [hq.2]⟩,m.right⟩

/-- The input consists only of admissibility and global attainment.
Both reflected packets refer to one original law. -/
theorem every_optimal_pair_bounds (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    ∃ T ∈ classical.canonical, S =ᵐ[classical.source] T ∧ h =ᵐ[volume] classical.fit T ∧
      ∀ y ∈ Icc (-6.15:ℝ) 6.15, Irremovable classical S y → PairBounds S T y := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  have hp : classical.σ = 5 := by norm_num [classical]
  obtain ⟨T,ht,he,hh,_,hd,_,U,hu,hf,he',hd',_⟩ := (every_optimal_central ha ho hk hp).1
  refine ⟨T,ht,he,hh,?_⟩
  intro y hy hi
  rcases le_total 0 y with h|h
  · obtain ⟨x,a,b,z,w⟩ := right_cover ht hk he hd.core y ⟨h,hy.2⟩ hi
    exact ⟨trace_enclosure ht w,x,z,intrinsic_neighbors w,w.means⟩
  obtain ⟨x,a,b,z,w⟩ := right_cover hu hk he' hd'.core (-y)
    ⟨by linarith only [h],by linarith only [hy.1]⟩ (reverse_irremovable hi)
  simpa only [neg_neg] using negative_pair ht hu hf w

/-- The four mean coordinates and trace jump at every central switch.
The neighboring intervals are complete source branches. -/
theorem every_optimal_central_means (ha : Admissible classical.source S h)
    (ho : classical.cost S h = classical.optimum) :
    (∃ y ∈ Ioo (-4:ℝ) 4, Irremovable classical S y) ∧
    ∀ y ∈ Icc (-6.15:ℝ) 6.15, Irremovable classical S y →
      (∀ V, V =ᵐ[classical.source] S → EssentialJump V y 5.932) ∧
      (∀ L U, SideLimits classical S y L U → U-L ∈ Ioo (5.932:ℝ) 7.222) ∧
      ∃ x z, Neighbors85 S x y z ∧
        let m := arcMean classical S x y
        let n := arcMean classical S y z
        n-m ∈ Ioo (5.932:ℝ) 7.565 ∧ |y-(m+n)/2| < 0.520 ∧
        y-m ∈ Ioo (2.617:ℝ) 4.150 ∧ n-y ∈ Ioo (2.617:ℝ) 4.150 := by
  obtain ⟨T,ht,he,_,hw⟩ := every_optimal_pair_bounds ha ho
  refine ⟨inner_cut ha ho,?_⟩
  intro y hy hi
  obtain ⟨hg,x,z,hn,hm⟩ := hw y hy hi
  refine ⟨fun _ hv => transfer_jump ht (hv.trans he) (by norm_num) hg.1,?_,
    x,z,hn,hm.gap,hm.offset,hm.left,hm.right⟩
  intro L U hl
  obtain ⟨rfl,rfl⟩ := (side_limits_iff ht he).mp hl
  exact hg

end Wits.Gaussian.V14.Staircase.Central77
