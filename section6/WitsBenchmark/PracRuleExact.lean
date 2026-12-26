/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleWeights

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem moment_integral (i : ℕ) :
    (∫ x in (-1:ℝ)..1, x^i) = (residue i:ℝ) / (i+1:ℝ) := by
  rw [integral_pow,one_pow,pow_succ,residue]
  by_cases he : i%2=0
  · rw [if_pos he,Even.neg_one_pow (Nat.even_iff.mpr he)]
    norm_num
  rw [if_neg he,Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

theorem moment_close (hi : i < 96) :
    |quadrature (fun x => x^i) - (∫ x in (-1:ℝ)..1, x^i)| < 1/10^76 := by
  have hp := scale_positive
  have h1 : (0:ℝ)<(i+1:ℝ)*(scale:ℝ)^(i+1) := by positivity
  rw [moment_integral,quadrature,moment_scale]
  have he : (totalPower i nodes:ℝ)/(scale:ℝ)^(i+1) - (residue i:ℝ)/(i+1:ℝ) =
      (((i:ℝ)+1)*(totalPower i nodes:ℝ)-(residue i:ℝ)*(scale:ℝ)^(i+1)) /
        (((i:ℝ)+1)*(scale:ℝ)^(i+1)) := by
    field_simp
  rw [he,abs_div,abs_of_pos h1,div_lt_div_iff₀ h1 (by positivity),one_mul]
  exact verified_moment hi

theorem total_weights : quadrature (fun _ => 1) < 2.01 := by
  have ht := moment_close (by decide : 0 < 96)
  rw [moment_integral] at ht
  norm_num [residue] at ht
  linarith only [(abs_lt.mp ht).2]

end Wits.Gaussian.Reference.Rule
