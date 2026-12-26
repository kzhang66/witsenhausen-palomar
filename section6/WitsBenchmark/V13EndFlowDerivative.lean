/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowCoordinates
public import WitsBenchmark.V13EndFlowAtCuts

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def atBoundary (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) (x : ℝ) :=
  f x * rowPrice K (postAt C f t) x (val (C i) t x)
def withinCell (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) (x : ℝ) :=
  2*(C i).q*f x * rowSlope K (postAt C f t) x (val (C i) t x)
def singleChange (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) (i : ι) :=
  (∫ x in left (C i) t..right (C i) t, withinCell C f K t i x) +
  (C i).vr * atBoundary C f K t i (right (C i) t) -
  (C i).vl * atBoundary C f K t i (left (C i) t)

theorem cell_formula [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (K : ℝ) (i : ι) :
    paymentSlope C f K t i + (∫ y, changeCell C f t i y) = singleChange C f K t i := by
  obtain ⟨_,hi,he⟩ := split_rows hf hp h i
  let c := C i
  have hu : IntegrableOn (push c f K t) (Ioc (left c t) (right c t)) :=
    (continuous_slice (effort_cont c hf K).2 t).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ (x) : withinCell C f K t i x = push (C i) f K t x + forceRow C f t i x :=
    (rowPush_eq _ _ _ _ _ _).symm
  have h₂ (x) : atBoundary C f K t i x = effort (C i) f K t x + lossRow C f t i x :=
    (rowCost_eq _ _ _ _ _ _).symm
  rw [he,paymentSlope,singleChange,traceTerm,slab]
  simp_rw [h₁,h₂,intervalIntegral.integral_of_le (h.ordered i).le]
  rw [integral_add hu hi]
  ring

def fitted (C : ι → Cell) (f : ℝ → ℝ) (K t : ℝ) :=
  payment C f K t + estimation C f t

theorem moving_first_variation [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) (K : ℝ) :
    HasDerivAt (fitted C f K) (∑ i, singleChange C f K t i) t := by
  obtain ⟨R,_,hd,hh⟩ := nearby C hf hs
  have h := hh t (Metric.mem_ball_self hd)
  have hi (i : ι) (_ : i ∈ Finset.univ) := (split_rows hf hp h i).1
  have he : (∫ y, bestChange C f t y) = ∑ i, ∫ y, changeCell C f t i y :=
    integral_finsetSum _ hi
  have hb := (pay_deriv C hf K t).add (differentiation hf hp hs).2.2
  rw [he,←Finset.sum_add_distrib] at hb
  simpa only [cell_formula hf hp h] using! hb

end Wits.Gaussian.V13.Flow
