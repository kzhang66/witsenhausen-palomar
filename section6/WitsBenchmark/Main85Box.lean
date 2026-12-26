/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main85Radius

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3400000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {a b x y z : ℝ}

/-- The four mean coordinates of the initial interval enclosure. -/
structure MeanBox (c m n : ℝ) : Prop where
  gap : n-m ∈ Ioo (5.932:ℝ) 7.565
  offset : |c-(m+n)/2| < 0.520
  left : c-m ∈ Ioo (2.617:ℝ) 4.150
  right : n-c ∈ Ioo (2.617:ℝ) 4.150

theorem mean_box {m n : ℝ} (hl : a-x ≤ 4.15) (hr : z-b ≤ 4.15)
    (hw : (a-x)+(z-b) ≤ 8.15) (hs : 6.193 < b-a) (hu : b-a < 7.222)
    (ho : |y-(a+b)/2| < 0.364)
    (hm : a-0.042*(a-x) < m ∧ m < a+0.042*(y-a))
    (hn : b-0.042*(b-y) < n ∧ n < b+0.042*(z-b)) : MeanBox y m n := by
  obtain ⟨he,hf⟩ := abs_lt.mp ho
  refine ⟨⟨?_,?_⟩,abs_lt.mpr ⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hm.2,hn.1,hs]
  · linarith only [hm.1,hn.2,hu,hw]
  · linarith only [hm.2,hn.2,hr,he,hu]
  · linarith only [hm.1,hn.1,hl,hf,hu]
  · linarith only [hm.2,he,hs]
  · linarith only [hm.1,hl,hf,hu]
  · linarith only [hn.1,hf,hs]
  · linarith only [hn.2,hr,he,hu]

def ArcRisk (f : ℝ → ℝ) (x a y : ℝ) : Prop :=
  ∀ t ∈ Icc x y, f (inverseBranch f a t) < 0.219

structure AtSwitch (p : Parameters) (S T : ℝ → ℝ) (x a y b z : ℝ) : Prop where
  prev : Irremovable p S x
  jump : Irremovable p S y
  nextCut : Irremovable p S z
  junction : Junction (R (p.fit T)) a b y
  leftArc : CentralArc S T (R (p.fit T)) x a y p
  rightArc : CentralArc S T (R (p.fit T)) y b z p
  leftWidth : y-x ∈ Ioo (5:ℝ) 8
  rightWidth : z-y ∈ Ioo (4.85:ℝ) 8.15
  centerOffset : |y-(a+b)/2| < 0.364
  means : MeanBox y (arcMean p S x y) (arcMean p S y z)
  leftRisk : ArcRisk (R (p.fit T)) x a y
  rightRisk : ArcRisk (R (p.fit T)) y b z
  traceGap : 5.843 < T y-leftSignal T y

theorem at_switch (ht : T ∈ p.canonical) (hk : p.k=0.2) (he : S =ᵐ[p.source] T)
    (hj : Junction (R (p.fit T)) a b y)
    (hL : CentralArc S T (R (p.fit T)) x a y p)
    (hR : CentralArc S T (R (p.fit T)) y b z p)
    (hx : Irremovable p S x) (hz : Irremovable p S z)
    (hl : a-x ∈ Ioo (2.5:ℝ) 4) (hr : z-b ∈ Ioo (2.15:ℝ) 4.15)
    (hs : Separated (R (p.fit T)) a b y) : AtSwitch p S T x a y b z := by
  have h := junction_offset ht hj hL.regular hR.regular hL.order.1.le hR.order.2.le
  have m := mean_radius ht he hL (inverse_fixed ht hj.pair.1 (hj.lower a ⟨le_rfl,hj.cut.1⟩))
  have n := mean_radius ht he hR (inverse_fixed ht hj.pair.2.1 (hj.higher b ⟨hj.cut.2,le_rfl⟩))
  have hjump := true_height ht hk he hj hs
  refine ⟨hx,hjump.2.2.2.1,hz,hj,hL,hR,
    ⟨by linarith only [hl.1,hj.left.1],by linarith only [hl.2,hj.left.2]⟩,
    ⟨by linarith only [hr.1,hs.2.2],by linarith only [hr.2,hj.right.2]⟩,h,?_,?_,?_,hjump.2.2.1⟩
  · exact mean_box (by linarith only [hl.2] : a-x ≤ 4.15) hr.2.le
      (by linarith only [hl.2,hr.2]) hj.close.2.2.1 hj.close.2.2.2 h m n
  · exact fun _ ht' => risk_on_arc ht hk hL (by linarith only [hl.2])
      (by linarith only [hj.left.2]) hj.close.1 ht'
  exact fun _ ht' => risk_on_arc ht hk hR (by linarith only [hj.right.2]) hr.2.le hj.close.2.1 ht'

end Wits.Gaussian.V14.Staircase.Central77
