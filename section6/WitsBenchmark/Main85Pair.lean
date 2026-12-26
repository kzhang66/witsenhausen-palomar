/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.Main85Reflect

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Staircase.Central77
open Parameters Reference Local Local.Low Trace Packet PacketEstimate
set_option maxHeartbeats 3200000
set_option autoImplicit false
set_option Elab.async false
variable {S T U : ℝ → ℝ} {x a y b z : ℝ}

theorem intrinsic_neighbors (w : AtSwitch classical S T x a y b z) :
    Neighbors85 S x y z :=
  ⟨⟨by linarith only [w.leftWidth.1],by linarith only [w.leftWidth.2]⟩,w.rightWidth,
   w.prev,w.jump,w.nextCut,fun _ h => (w.leftArc.interior _ h).2.1,
   fun _ h => (w.rightArc.interior _ h).2.1⟩

theorem unique_neighbors {l r : ℝ} (w : Neighbors85 S x y z)
    (h₁ : l < y) (h₂ : y < r) (il : Irremovable classical S l)
    (ir : Irremovable classical S r)
    (nl : ∀ t ∈ Ioo l y, ¬ Irremovable classical S t)
    (nr : ∀ t ∈ Ioo y r, ¬ Irremovable classical S t) : l=x ∧ r=z := by
  have hx : x < y := by linarith only [w.left.1]
  have hz : y < z := by linarith only [w.right.1]
  exact ⟨le_antisymm (le_of_not_gt fun h => w.leftClear l ⟨h,h₁⟩ il)
    (le_of_not_gt fun h => nl x ⟨h,hx⟩ w.prev),
    le_antisymm (le_of_not_gt fun h => nr z ⟨hz,h⟩ w.nextCut)
    (le_of_not_gt fun h => w.rightClear r ⟨h₂,h⟩ ir)⟩

theorem reflect_height (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : U =ᵐ[classical.source] Remote.flipLaw T) (y : ℝ) :
    T (-y) - leftSignal T (-y) = U y - leftSignal U y := by
  have h₁ : Tendsto (fun t : ℝ => -t) (𝓝[<] (-y)) (𝓝[>] y) := by
    simpa using (tendsto_neg_nhdsLT (a := -y))
  have h₂ : Tendsto (fun t : ℝ => -t) (𝓝[>] (-y)) (𝓝[<] y) := by
    simpa using (tendsto_neg_nhdsGT (a := -y))
  have hl : Tendsto U (𝓝[<] y) (𝓝 (leftSignal U y)) :=
    (mono_choice classical.Kpos (Remote.canonical_policy hu).opt).tendsto_nhdsLT y
  have ef : Remote.flipLaw U =ᵐ[classical.source] T := by
    have e := reflected_ae he
    rwa [show Remote.flipLaw (Remote.flipLaw T) = T by funext t;simp [Remote.flipLaw]] at e
  have h : SideLimits classical T (-y) (-U y) (-leftSignal U y) :=
    ⟨_,ef,((hu.2.2 y).comp h₁).neg,(hl.comp h₂).neg⟩
  obtain ⟨h₃,h₄⟩ := (side_limits_iff ht (Filter.EventuallyEq.rfl)).mp h
  rw [← h₃,← h₄,neg_sub_neg]

def PairBounds (S T : ℝ → ℝ) (y : ℝ) : Prop :=
  T y-leftSignal T y ∈ Ioo (5.932:ℝ) 7.222 ∧
  ∃ x z, Neighbors85 S x y z ∧ MeanBox y (arcMean classical S x y) (arcMean classical S y z)

theorem negative_pair (ht : T ∈ classical.canonical) (hu : U ∈ classical.canonical)
    (he : U =ᵐ[classical.source] Remote.flipLaw T)
    (w : AtSwitch classical (Remote.flipLaw S) U x a y b z) : PairBounds S T (-y) := by
  have h := intrinsic_neighbors w
  refine ⟨by rw [reflect_height ht hu he y];exact trace_enclosure hu w,
    -z,-x,reflected_neighbors h,?_⟩
  have hb := flip_box w.means
  rw [flip_mean S (show x < y by linarith only [h.left.1]),
      flip_mean S (show y < z by linarith only [h.right.1]),neg_neg,neg_neg] at hb
  exact hb

end Wits.Gaussian.V14.Staircase.Central77
