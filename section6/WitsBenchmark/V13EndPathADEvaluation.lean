/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADZero

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

def payCell (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  argW θ i x*(0.04*(cellSeries θ i x-argX θ i x)^2)
def payObs (θ : ℝ) (i : Fin 13) (x y : ℝ) :=
  argW θ i x*activeObs false θ i x y

theorem phase_payment (ht : |θ-pinned| ≤ 0.004) :
    payment (trialCells θ 0) sourcePdf 0.04 0 = ∑ i, referenceW (payCell θ i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (nominal_xy ht (fun x u => 0.04*(u-x)^2) i)
  simp only [slab,effort,Flow.val,left,right,cut,trialCells,zero_mul,add_zero]
  refine intervalIntegral.integral_congr ?_
  intro x _
  ring

theorem phase_square (ht : |θ-pinned| ≤ 0.004) (y : ℝ) :
    best (trialCells θ 0) sourcePdf 0 y = ∑ i, referenceW (fun x => payObs θ i x y) := by
  have hr : receiver (trialCells θ 0) sourcePdf y 0 0 = fitted0 θ y :=
    (congrFun (trial_post θ 0) y).trans (wide_fit_physical ht y)
  rw [best,hr,square]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (nominal_xy ht (fun _ u => (u-fitted0 θ y)^2*gauss (y-u)) i)
  simp only [slab,Flow.loss,Flow.density,zed,Flow.val,left,right,cut,trialCells,zero_mul,add_zero]
  refine intervalIntegral.integral_congr ?_
  intro x _
  ring

theorem phase_estimation (ht : |θ-pinned| ≤ 0.004) :
    estimation (trialCells θ 0) sourcePdf 0 =
    ∑ i, referenceW (fun x => argW θ i x*obsInt false false θ i x) := by
  have hc (i : Fin 13) : Continuous (Function.uncurry (payObs θ i)) :=
    (argW_cont continuous_const continuous_fst i).mul (phase_rows_cont ht false i).1
  have hb (i : Fin 13) (x : ℝ) (hx : |x| ≤ 1) (y : ℝ) :
      |payObs θ i x y| ≤ commonCap y := by
    rw [payObs,abs_mul,abs_of_pos (wide_mass ht i x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((wide_mass ht i x).2.trans (by norm_num))).trans
      (active_common ht hx false i y).1
  simp only [estimation,phase_square ht]
  rw [←phase_exchange hc commonCap_int hb]
  simp only [payObs,integral_const_mul,obsInt,obsMu,Bool.false_eq_true,if_false]

end Wits.Gaussian.V13.FixedPath
