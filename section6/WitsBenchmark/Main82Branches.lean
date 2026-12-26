/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main82Mean

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 2200000
set_option maxRecDepth 24000
set_option autoImplicit false
set_option Elab.async false
variable {p : Parameters} {S T : ℝ → ℝ} {x y z a b c d u v l r : ℝ}

/-- The branch is bounded by actual switches. The incoming trace at y
excludes the jump to the next branch. -/
structure FullArc (p : Parameters) (S T : ℝ → ℝ) (x y a b : ℝ) : Prop where
  spacing : y-x ∈ Ioo a b
  left : Irremovable p S x
  right : Irremovable p S y
  clear : ∀ z ∈ Ioo x y, ¬ Irremovable p S z
  analytic : ∀ z ∈ Ioo x y, Gentle T z
  bounds : ∀ z ∈ Ioo x y, T x < T z ∧ T z < leftSignal T y
  mean : T x < arcMean p S x y ∧ arcMean p S x y < leftSignal T y
  growth : 0 < leftSignal T y - T x ∧ leftSignal T y - T x < 0.042*(y-x)
  diameter : leftSignal T y - T x < 0.042*b

theorem full_arc (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (w : Adaptive p S T u v l r) (hx : u ≤ x) (hy : y ≤ r)
    (ha : 0 ≤ a) (hs : y-x ∈ Ioo a b)
    (i : Irremovable p S x) (j : Irremovable p S y)
    (hn : ∀ z ∈ Ioo x y, ¬ Irremovable p S z) : FullArc p S T x y a b := by
  have hg : ∀ z ∈ Ioo x y, Gentle T z :=
    fun z hz => w.smooth z ⟨hx.trans_lt hz.1,hz.2.trans_le hy⟩ (hn z hz)
  have hxy := sub_pos.mp (ha.trans_lt hs.1)
  have hd := trace_secant ht hxy hg
  exact ⟨hs,i,j,hn,hg,arc_strict ht hg,arc_mean_inside ht he hxy hg,hd,
    hd.2.trans (mul_lt_mul_of_pos_left hs.2 (by norm_num))⟩

/-- Adjacent conditional means differ by strictly more than the trace jump.
The excess is controlled by both within-branch diameters. -/
def JointMean (p : Parameters) (S T : ℝ → ℝ) (x y z : ℝ) : Prop :=
  5.843 ≤ T y - leftSignal T y ∧
  0 < arcMean p S y z - arcMean p S x y - (T y - leftSignal T y) ∧
  arcMean p S y z - arcMean p S x y - (T y - leftSignal T y) <
    0.042*(z-x) ∧ 5.843 < arcMean p S y z - arcMean p S x y

theorem joint_mean (ht : T ∈ p.canonical) (he : S =ᵐ[p.source] T)
    (h₁ : FullArc p S T x y a b) (h₂ : FullArc p S T y z c d)
    (hj : ∀ V, V =ᵐ[p.source] S → EssentialJump V y 5.843) :
    JointMean p S T x y z := by
  have hl : SideLimits p S y (leftSignal T y) (T y) :=
    (side_limits_iff ht he).mpr ⟨rfl,rfl⟩
  have H := height_of_witnesses hl hj
  refine ⟨H,?_,?_,?_⟩
  · linarith only [h₁.mean.2,h₂.mean.1]
  · linarith only [h₁.mean.1,h₂.mean.2,h₁.growth.2,h₂.growth.2]
  · linarith only [h₁.mean.2,h₂.mean.1,H]

end Wits.Gaussian.V14.Staircase.Central77
