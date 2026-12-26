/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABCos_M

@[expose] public section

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

theorem small_weight_tail (h : StripData m U) (a : ℝ) :
    farTotal m U a a < 2*Real.exp (-128) := by
  have hc : unitFactor < 0.4 := normal_hull.2.trans (by norm_num)
  have he : (∑ i, m i)*(unitFactor*Real.exp (-128)) < 2*Real.exp (-128) := by
    rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right ((mul_le_mul_of_nonneg_right h.total norm_pos.le).trans_lt
      (by linarith only [hc])) (Real.exp_pos _)
  rw [Finset.sum_mul] at he
  refine lt_of_le_of_lt (Finset.sum_le_sum fun j _ => ?_) he
  rw [farPart]
  split
  · exact (mul_pos (h.positive _) (mul_pos norm_pos (Real.exp_pos _))).le
  next hj =>
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) (lt_of_not_ge hj).le 2
    rw [abs_sub_comm,sq_abs] at hs
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hs])) norm_pos.le) (h.positive _).le

theorem real_floor (h : StripData m U) (ha : |a| ≤ 44) :
    Real.exp (-80) < rDensity m U a := by
  obtain ⟨j,hj⟩ := h.witness a ha
  exact hj.trans_le (Finset.single_le_sum (f:=rWeight m U a)
    (fun i _ => (weight_pos h _ _).le) (Finset.mem_univ j))

theorem relative_far (h : StripData m U) (x : ℝ) :
    farTotal m U (clipped44 x) x < 0.001*rDensity m U x := by
  have hl := (small_weight_tail h (clipped44 x)).trans
    (slim_tail.trans (mul_lt_mul_of_pos_left (real_floor h (clip_bounds x)) (by norm_num)))
  exact (div_lt_iff₀ (real_weight_pos h x)).mp ((posterior_fraction h x).trans_lt
    ((div_lt_iff₀ (real_weight_pos h _)).mpr hl))

theorem rotate_weight (h : StripData m U) (x : ℝ) (ht : |t| ≤ 0.084) (j : ι) :
    0.224*rWeight m U x j-1.224*farPart m U (clipped44 x) x j ≤
      rWeight m U x j * Real.cos ((U j-clipped44 x)*t) := by
  have hp := weight_pos h x j
  rw [farPart]
  split
  next hj => linarith only [mul_le_mul_of_nonneg_left (turn_cos ht hj).le hp.le]
  linarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos ((U j-clipped44 x)*t)) hp.le]

end Wits.Gaussian.V13.FixedPath
