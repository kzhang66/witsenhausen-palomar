/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main95Anchor
public import WitsBenchmark.Main91Wings

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {S T : ℝ → ℝ}

/-- Keep the first exterior anchor and the preceding junction on the
same branch. The inner cut may lie beyond the fixed central window. -/
def Front125 (T : ℝ → ℝ) (l r b : ℝ) : Prop :=
  (∃ a, Anchor95 T (R (classical.fit T)) a b r ∧ 2.7 < a-l) ∧
  T l-leftSignal T l ∈ Ioo (5.932:ℝ) 7.222

theorem one_wing125 (ht : T ∈ classical.canonical)
    (he : S =ᵐ[classical.source] T) :
    ∃ c l r b, Wing classical S (R (classical.fit T)) c l r ∧
      (∀ x ∈ Ioo l r, Sharp91 T x) ∧ Contact T r b ∧ 10.134 < b ∧ Front125 T l r b := by
  have hk : classical.k = 0.2 := by norm_num [classical]
  have hp : classical.σ = 5 := by norm_num [classical]
  have hc₀ := canonical_main T ht
  have hm := middle_of_packet ht hk he hc₀
  obtain ⟨c,a,b,_,l,r,hc,hj,hb,_,reg,sep⟩ := hc₀.2.2
  obtain ⟨d,x,hx,hL⟩ := branch_before hm hj hc
  have ha := arc_of_junction ht hk he hj reg
    (show a < r by linarith only [hb.distance.1]) hb.outgoing
    (fun t h => (hb.unique t ⟨h.1,h.2.trans (by linarith only [hb.spacing.1,hb.distance.2])⟩).mp)
  have hs := true_height ht hk he hj sep
  have jump (V : ℝ → ℝ) (hv : V =ᵐ[classical.source] S) : EssentialJump V r 4.2 :=
    transfer_jump ht (hv.trans he) (by norm_num) (by linarith only [hb.jump])
  have w := at_switch ht hk he hj hL ha (cut_from_junction ht hk he hx)
    (show Irremovable classical S r from fun V hv => (jump V hv).1) hx.right hb.distance sep
  refine ⟨c,l,r,b,⟨hj.pair.1,hc,?_,⟨hs.1,hj.left.2⟩,
    ⟨by linarith only [hj.right.2,hb.start.1],by linarith only [hs.2.1,hb.start.2]⟩,
    ⟨by linarith only [hb.start.1,hb.distance.1],by linarith only [hb.start.2,hb.distance.2]⟩,
    ⟨w.rightWidth,fun V hv => ⟨hs.2.2.2.2 V hv,jump V hv⟩,fun z hz => (ha.interior z hz).2.1⟩,?_⟩,
    fun _ hz => sharp_arc91 ht hk ha hz,contact_of_exterior ht hk hb,
    next_center90 (E5.located ht hk hp).2.2 hb,⟨a,anchor95_of_junction hc hj hb,hs.2.1⟩,
    trace_enclosure ht w⟩
  · intro y hy hy'
    apply le_of_not_gt
    intro h
    have hh := hj.pair.2.2.2 y hy h
    exact (not_lt_of_ge ((abs_le.mp hy').2)) (hb.start.1.trans_le hh)
  intro z hz hi
  exact hz.2.ne (switch_unique ht hk he hj ⟨hz.1,hz.2.le.trans hj.cut.2⟩ hi)

end Wits.Gaussian.V14.Staircase.Central77
