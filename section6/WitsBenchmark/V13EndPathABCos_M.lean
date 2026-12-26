/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathABTilt

@[expose] public section

/-! ### V13EndPathABCos -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

theorem cos_1344 : 0.224 < Real.cos (16*0.084) := by
  have hh := Real.sin_bound (by rw [abs_of_pos (by norm_num : (0:ℝ)<0.2267)];norm_num : |(0.2267:ℝ)| ≤ 1)
  have hl : 0.224 < Real.sin 0.2267 := by
    have ht := (abs_le.mp hh).1
    rw [abs_of_pos (by norm_num : (0:ℝ)<0.2267)] at ht
    linarith only [ht]
  rw [←Real.sin_pi_div_two_sub]
  exact hl.trans_le (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_gt_d4]))

theorem turn_cos (ht : |t| ≤ 0.084) (hu : |u-a| ≤ 16) :
    0.224 < Real.cos ((u-a)*t) := by
  have he : |(u-a)*t| ≤ 16*0.084 := by
    rw [abs_mul]
    exact mul_le_mul hu ht (abs_nonneg _) (by norm_num)
  rw [←Real.cos_abs]
  exact cos_1344.trans_le
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_d4]) he)

theorem slim_tail : 2*Real.exp (-128) < 0.001*Real.exp (-80) := by
  rw [show (-128:ℝ) = -48+ -80 by norm_num,Real.exp_add,←mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num)
    (show (2.718:ℝ)^48 ≤ Real.exp 48 by simpa using exp_lower_nat 48))
    (by norm_num : (0:ℝ)≤2)).trans_lt ?_
  norm_num

end Wits.Gaussian.V13.FixedPath
end
end

/-! ### V13EndPathABFraction -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

theorem density_split (m U : ι → ℝ) (a x : ℝ) :
    rDensity m U x = farTotal m U a x + ∑ j, nearPart m U a x j := by
  rw [rDensity,farTotal,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [farPart,nearPart]
  split <;> simp

theorem tilt_compare (h : StripData m U) (x : ℝ) (i j : ι) :
    farPart m U (clipped44 x) x i * nearPart m U (clipped44 x) (clipped44 x) j ≤
      farPart m U (clipped44 x) (clipped44 x) i * nearPart m U (clipped44 x) x j := by
  unfold farPart nearPart
  by_cases hi : |U i-clipped44 x| ≤ 16
  · simp [hi]
  by_cases hj : |U j-clipped44 x| ≤ 16
  · simp only [if_neg hi,if_pos hj,rWeight]
    rw [mul_mul_mul_comm, mul_mul_mul_comm (m i) (gauss (clipped44 x-U i))]
    exact mul_le_mul_of_nonneg_left (gaussian_tilt (clip_order x (h.limits i) hi hj))
      (mul_pos (h.positive _) (h.positive _)).le
  simp [hj]

theorem fraction_shrinks (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x * rDensity m U (clipped44 x) ≤
    farTotal m U (clipped44 x) (clipped44 x)*rDensity m U x := by
  rw [density_split m U (clipped44 x) (clipped44 x),density_split m U (clipped44 x) x,
    mul_add,mul_add,mul_comm (farTotal m U (clipped44 x) (clipped44 x))
      (farTotal m U (clipped44 x) x),add_le_add_iff_left]
  rw [farTotal,farTotal,Finset.sum_mul_sum,Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => tilt_compare h x i j

theorem real_weight_pos (h : StripData m U) (x : ℝ) : 0 < rDensity m U x := by
  obtain ⟨j,_⟩ := h.witness 0 (by norm_num)
  exact (weight_pos h x j).trans_le
    (Finset.single_le_sum (f:=rWeight m U x) (fun l _ => (weight_pos h x l).le) (Finset.mem_univ j))

theorem posterior_fraction (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x / rDensity m U x ≤
    farTotal m U (clipped44 x) (clipped44 x)/rDensity m U (clipped44 x) :=
  (div_le_div_iff₀ (real_weight_pos h _) (real_weight_pos h _)).mpr (fraction_shrinks h x)

end Wits.Gaussian.V13.FixedPath
end
end
