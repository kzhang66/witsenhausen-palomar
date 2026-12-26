/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZRealRule
public import WitsBenchmark.V13EndPathZRemainder

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}

variable {f : ℝ → ℝ} {B r : ℝ} {F : ℂ → ℂ}

theorem coeff_total (h : DiskBound f F B) (n : ℕ) :
    ∑ k ∈ Finset.range n, |tcoeff F k| ≤ 1.4*B := by
  have hp := positive_B h
  have hg := hasSum_geometric_of_lt_one (show 0 ≤ (3.5:ℝ)⁻¹ by norm_num) (by norm_num)
  refine (Finset.sum_le_sum fun k _ => h.coefficient k).trans ?_
  rw [←Finset.mul_sum,mul_comm]
  apply mul_le_mul_of_nonneg_right _ hp
  have he := hg.summable.sum_le_tsum (Finset.range n) (fun k _ => by positivity)
  rw [hg.tsum_eq] at he
  exact he.trans (by norm_num)

theorem trunc_continuous (F : ℂ → ℂ) (n : ℕ) : Continuous (truncW F n) := by
  unfold truncW
  fun_prop

theorem integration_polynomial (F : ℂ → ℂ) (n : ℕ) :
    discreteW (truncW F n)-referenceW (truncW F n) =
    ∑ k ∈ Finset.range n, (discreteW (fun x => x^k)-referenceW (fun x => x^k))*tcoeff F k := by
  have hi (k : ℕ) (_ : k ∈ Finset.range n) :
      IntervalIntegrable (fun x => x^k*tcoeff F k) volume (-1:ℝ) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold discreteW referenceW truncW
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,intervalIntegral.integral_finsetSum hi,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sub_mul,Finset.sum_mul,intervalIntegral.integral_mul_const]
  simp only [mul_assoc]

theorem rule_poly (h : DiskBound f F B) :
    |discreteW (truncW F 96)-referenceW (truncW F 96)| ≤ B*(2/10^76) := by
  rw [integration_polynomial]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le (Finset.range 96) (fun k =>
    (discreteW (fun x => x^k)-referenceW (fun x => x^k))*tcoeff F k)) ?_
  have hc := mul_le_mul_of_nonneg_left (coeff_total h 96) (by norm_num : (0:ℝ)≤1/10^76)
  refine le_trans ?_ (le_trans hc (by linarith [positive_B h]))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (rule_moments k (Finset.mem_range.mp hk)).le (abs_nonneg _)

theorem weights_norm : ∑ j, |ruleCoeff j| ≤ 2.01 := by
  have hq := (abs_lt.mp (rule_moments 0 (by decide))).2
  simp only [pow_zero,referenceW,discreteW,mul_one,intervalIntegral.integral_const,
    smul_eq_mul] at hq
  rw [Finset.sum_congr (s₂:=Finset.univ) (g:=ruleCoeff) rfl (fun j _ =>
    abs_of_pos (lt_trans (by norm_num : (0:ℝ)<0.002) (nodes_checked j).1))]
  linarith

end Wits.Gaussian.V13.FixedPath
