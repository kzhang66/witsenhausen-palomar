/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSplitPrices
public import WitsBenchmark.V11CostTransfer_T
public import Wits.CanonicalPoints

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
def tailRate (T : ℝ → ℝ) (O : Set ℝ) (L : ℝ) (x : ℝ) :=
  price O (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T)
    L (classical.k^2) x (T x)

theorem tail_measurable (ht : T ∈ classical.canonical) (O : Set ℝ) (L : ℝ) :
    Measurable (tailRate T O L) := by
  haveI := cond_isProbabilityMeasure TwoPass.mass_D
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=cond classical.source TwoPass.D) ht.1.sig.aemeasurable).mpr inferInstance
  have ht' := ht.1.sig
  have hp : Measurable (innerObs classical TwoPass.D T) :=
    measurable_const.mul (V11.Swap.density_meas _)
  have hh : Measurable (innerFit classical TwoPass.D T) := (post_cont _).measurable
  have hc : Measurable (fun w : ℝ × ℝ =>
      charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L (T w.1) w.2) := by
    unfold charge Packet.φ gaussianPDFReal
    fun_prop
  have hi : Measurable (fun x : ℝ => ∫ y in O,
      charge (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) L (T x) y) :=
    hc.stronglyMeasurable.integral_prod_right'.measurable
  exact (measurable_const.mul ((ht'.sub measurable_id).pow_const 2)).add hi

theorem tail_integrable (ht : T ∈ classical.canonical) (O : Set ℝ) (hl : 0 < L) :
    Integrable (tailRate T O L) classical.source := by
  have hm := (compatible ht.1 TwoPass.mass_D).1
  let C := L⁻¹*(∫ y in O, lost (innerObs classical TwoPass.D T)
    (innerFit classical TwoPass.D T) (classical.fit T) y)
  refine ((row_int ht.1 (classical.k^2)).add (integrable_const C)).mono'
    (tail_measurable ht O L).aestronglyMeasurable ?_
  filter_upwards with x
  have h0 : 0 ≤ tailRate T O L x := add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (integral_nonneg (charge_lower hm.pos hl (T x)))
  rw [Real.norm_eq_abs,abs_of_nonneg h0]
  exact price_le hm hl _ _ _ _

/-- A null group may use any positive L. Its integral is zero. -/
def budget (A : Set ℝ) (α : ℝ) :=
  if classical.source.real A = 0 then 1 else classical.source.real A / α

theorem budget_ok (A : Set ℝ) (ha : 0 < α) :
    0 < budget A α ∧ classical.source.real A ≤ α * budget A α := by
  unfold budget
  split
  · next h => rw [h,mul_one];exact ⟨one_pos,ha.le⟩
  next h =>
    exact ⟨div_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm h)) ha,
      (mul_div_cancel₀ _ ha.ne').symm.le⟩

def exactGroup (ht : T ∈ classical.canonical) (O : Set ℝ) (hA : MeasurableSet A)
    (ha : 0 < α) : Group classical.source (classical.k^2) T
      (innerObs classical TwoPass.D T) (innerFit classical TwoPass.D T) O α where
  A := A
  L := budget A α
  f := tailRate T O (budget A α)
  meas := hA
  pos := (budget_ok A ha).1
  mass := (budget_ok A ha).2
  int := (tail_integrable ht O (budget_ok A ha).1).integrableOn
  rows := .of_forall fun _ => le_rfl
end Wits.Gaussian.V14.RayProof
