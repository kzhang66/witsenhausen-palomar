/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYFrobenius
public import WitsBenchmark.V13EndPathXLink

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem q_integral (θ x : ℝ) (v : Fin 14 → ℝ) :
    pairing (n:=12) (trialCells θ v) sourcePdf x (fieldQ (n:=12) (trialCells θ v))
        (fieldQ (n:=12) (trialCells θ v)) =
      ∑ i, cellMass (displaced θ (fun j => x*v j)) i * lifted v i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [fieldQ]
  rw [intervalIntegral.integral_const_mul,mul_comm,sq]
  rfl

theorem cut_box (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    nearCuts (displaced θ (fun j => x*v j)) :=
  fun i => (cut_displacement ht (v:=fun j => x*v j) (small_part hv hx) i).trans (by norm_num)

theorem q_norm_sq (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf x
        (fieldQ (n:=12) (trialCells θ v)) ^ 2 ≤ 6.24*speedZero v^2 := by
  rw [fieldNorm,Real.sq_sqrt (nonnegative_pair sourcePdf_pos (trial_width ht hv x hx) _),
    q_integral]
  exact lift_squares (cut_box ht hv x hx) v

theorem q_norm (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf x
      (fieldQ (n:=12) (trialCells θ v)) ≤ 2.6*speedZero v := by
  have hh : 0 ≤ speedZero v := Real.sqrt_nonneg _
  nlinarith only [hh,sq_nonneg (speedZero v),q_norm_sq ht hv x hx]

theorem speed_bounds (ht : |θ-pinned| ≤ 0.000000035)
    (hv : ∀ j, |v j| ≤ 0.002) (h₇ : v 7 = 0) :
    0.99*speedZero v^2 ≤ actualV θ v^2 ∧ actualV θ v^2 ≤ 1.01*speedZero v^2 := by
  have hh := real_density_ratio ht hv h₇ 0 (left_mem_Icc.mpr zero_le_one)
  rw [←speed_insert θ,←actualV_square]
  constructor
  · rw [velSq,velSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases he : (trialCells θ v k.succ).vl = 0
    · simp [he]
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh k he).1 (sq_nonneg _)
  · exact vel_compare _ fun k hk => (hh k hk).2

end Wits.Gaussian.V13.FixedPath
