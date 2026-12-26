/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main85Box

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T f : ℝ → ℝ} {a b x y z : ℝ}

theorem branch_before (hm : MiddleBounds p S T f)
    (hj : Junction f a b y) (ha : |a| ≤ 4) :
    ∃ d x, Junction f d a x ∧ CentralArc S T f x a y p := by
  obtain ⟨d,x,c,t,hx,ht,_,_,hw⟩ := hm.1 a hj.pair.1 ha
  have e := Geo.next_unique ht.pair hj.pair
  subst c
  have eq := (hj.unique t ht.cut).mp ((ht.unique t ht.cut).mpr rfl)
  subst t
  exact ⟨d,x,hx,hw⟩

def RightCover (p : Parameters) (S T : ℝ → ℝ) : Prop :=
  ∀ y ∈ Icc (0:ℝ) 6.15, Irremovable p S y → ∃ x a b z, AtSwitch p S T x a y b z

/-- No enumeration of the global jumps is assumed. The last central
center and its predecessor suffice to cover this entire half interval. -/
theorem right_cover (ht : T ∈ p.canonical) (hk : p.k=0.2)
    (he : S =ᵐ[p.source] T) (hc : MainAndOuter (R (p.fit T)) T) : RightCover p S T := by
  have hm := middle_of_packet ht hk he hc
  obtain ⟨a,b,c,_,y,z,ha,hj,hb,_,hreg,hs⟩ := hc.2.2
  obtain ⟨d,x,hx,hL⟩ := branch_before hm hj ha
  have hR := arc_of_junction ht hk he hj hreg
    (show b < z by linarith only [hb.distance.1]) hb.outgoing
    (fun t h => (hb.unique t ⟨h.1,h.2.trans
      (by linarith only [hb.spacing.1,hb.distance.2])⟩).mp)
  have hi := cut_from_junction ht hk he hx
  have hj' := cut_from_junction ht hk he hj
  have hz : Irremovable p S z := fun V hv => (transfer_jump ht (hv.trans he) (by norm_num) hb.jump).1
  intro t h hcut
  rcases lt_trichotomy t y with hty|e|hyt
  · have htx : t ≤ x := le_of_not_gt fun hxt => (hL.interior t ⟨hxt,hty⟩).2.1 hcut
    have hd : |d| ≤ 4 := abs_le.mpr
      ⟨by linarith only [h.1,htx,hx.left.2],by linarith only [(abs_le.mp ha).2,hx.close.2.2.1]⟩
    have eq := switch_unique ht hk he hx
      ⟨by linarith only [h.1,hx.close.2.2.1,(abs_le.mp ha).2],htx.trans hx.cut.2⟩ hcut
    subst t
    obtain ⟨_,w,hw,hA⟩ := branch_before hm hx hd
    exact ⟨w,d,a,y,at_switch ht hk he hx hA hL (cut_from_junction ht hk he hw) hj'
      hw.right ⟨by linarith only [hj.left.1],by linarith only [hj.left.2]⟩ (hc.2.1 d a x hx hd ha)⟩
  · subst t
    exact ⟨x,a,b,z,at_switch ht hk he hj hL hR hi hz hx.right hb.distance hs⟩
  exact ((hR.interior t ⟨hyt,by linarith only [h.2,hb.start.1,hb.distance.1]⟩).2.1 hcut).elim

end Wits.Gaussian.V14.Staircase.Central77
