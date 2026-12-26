/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowSwap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def changeCell (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (y : ℝ) :=
  slab (C i) (force (C i) f y (receiver C f y 0 t)) t +
    traceTerm (C i) (loss (C i) f y (receiver C f y 0 t)) t

def lossRow (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (x : ℝ) :=
  ∫ y, obsLoss C f t i y x
def forceRow (C : ι → Cell) (f : ℝ → ℝ) (t : ℝ) (i : ι) (x : ℝ) :=
  ∫ y, obsForce C f t i y x

theorem split_rows [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (h : Window C f R t) (i : ι) :
    Integrable (changeCell C f t i) ∧
    IntegrableOn (forceRow C f t i) (Ioc (left (C i) t) (right (C i) t)) ∧
    (∫ y, changeCell C f t i y) =
      (∫ x in left (C i) t..right (C i) t, forceRow C f t i x) +
      ((C i).vr * lossRow C f t i (right (C i) t) - (C i).vl * lossRow C f t i (left (C i) t)) := by
  obtain ⟨hi,he⟩ := obs_integrals hf hp h i
  let c := C i
  let l := left c t
  let r := right c t
  have hl : l ≤ r := (h.ordered i).le
  have hu := (he r (right_mem_Icc.mpr hl)).const_mul c.vr
  have hv := (he l (left_mem_Icc.mpr hl)).const_mul c.vl
  have hq : Integrable (fun y => ∫ x in l..r, obsForce C f t i y x) := by
    simp_rw [intervalIntegral.integral_of_le hl]
    exact hi.integral_prod_left
  refine ⟨hq.add (hu.sub hv),hi.integral_prod_right,?_⟩
  change (∫ y, ((∫ x in l..r, obsForce C f t i y x) +
    (c.vr*obsLoss C f t i y r-c.vl*obsLoss C f t i y l))) =
    (∫ x in l..r, forceRow C f t i x) + (c.vr*lossRow C f t i r-c.vl*lossRow C f t i l)
  have hsub : Integrable (fun y => c.vr*obsLoss C f t i y r-c.vl*obsLoss C f t i y l) :=
    hu.sub hv
  rw [integral_add hq hsub,integral_sub hu hv,integral_const_mul,integral_const_mul,
    intervalIntegral.integral_of_le hl]
  simp_rw [intervalIntegral.integral_of_le hl]
  rw [integral_integral_swap (f:=obsForce C f t i) hi]
  rfl

end Wits.Gaussian.V13.Flow
