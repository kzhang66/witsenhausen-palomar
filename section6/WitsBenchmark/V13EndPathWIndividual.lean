/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWRowControl

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

theorem row_integrable (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (force : Bool) : Integrable (rowPart force h u) := by
  refine (real_base_integral u).1.mono' ?_ (ae_of_all _ fun y => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold rowPart
    cases force <;> simp only [gauss,forceFactor,lossFactor,Bool.false_eq_true,
      if_false,if_true] <;> fun_prop
  · rw [Real.norm_eq_abs];exact real_major force (hh y) hu

theorem real_trunc (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (force : Bool) (x : ℝ) :
    |row0 force h x u-shortRow force h x u| < 1/10^42 := by
  rw [real_row,shortRow,add_sub_add_left_eq_sub,←Real.norm_eq_abs]
  have hb (y : ℝ) (hy : 60 ≤ |y|) := row_decay hy hu (hh y) force
  simp only [←part_cast,Complex.norm_real] at hb
  exact (truncation (by norm_num) (row_integrable hm hh hu force) hb).trans_lt (by norm_num)

theorem real_row_range (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (hx : |x| ≤ 50) (force : Bool) :
    |row0 force h x u| ≤ 9700 := by
  have hd : |u-x| ≤ 95 := (abs_sub _ _).trans ((add_le_add hu hx).trans (by norm_num))
  have ha : |if force then u-x else (u-x)^2| ≤ (95:ℝ)^2 := by
    split
    · exact hd.trans (by norm_num)
    · rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hd _
  have hi : |∫ y, rowPart force h u y| ≤ 9250 := by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (real_base_integral u).1
      (ae_of_all _ fun y => ?_)).trans_eq (real_base_integral u).2
    rw [Real.norm_eq_abs];exact real_major force (hh y) hu
  rw [real_row]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith

theorem short_range (hm : Measurable h) (hh : ∀ y, |h y| ≤ 45)
    (hu : |u| ≤ 45) (hx : |x| ≤ 50) (force : Bool) :
    |shortRow force h x u| < 10^4 := by
  have he := real_trunc hm hh hu force x
  rw [abs_sub_comm] at he
  linarith [real_row_range hh hu hx force,
    (abs_sub_abs_le_abs_sub (shortRow force h x u) (row0 force h x u)).trans_lt he]

end Wits.Gaussian.V13.FixedPath
