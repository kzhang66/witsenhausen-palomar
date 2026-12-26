/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleEndpoints
public import WitsBenchmark.PracNodeIntegers

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Raw

theorem scale_code : (den:ℤ) = (S:ℤ) := by decide +kernel
theorem normal_code : (normal:ℤ) = (C:ℤ) := by decide +kernel
theorem base_code : (base:ℤ) = (scale:ℤ) := by decide +kernel
theorem base_pos : 0 < base := by decide +kernel
theorem den_pos : 0 < den := by decide +kernel

theorem fold_code (a : ℤ) (n : ℕ) : foldI a n = stage a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldI,stage,ih,scale_code]
    rfl

theorem squares_code (a : ℤ) (n : ℕ) : squares n a = iterateSq a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [squares,iterateSq,ih,scale_code]

theorem fixed_fraction (a : ℤ) {d : ℤ} (hd : 0 < d) :
    a*den/d = round ((a:ℝ)/d) := by
  rw [round,div_mul_eq_mul_div,← show (den:ℝ)=(S:ℝ) by exact_mod_cast scale_code,
      ← Int.cast_mul,floor_divided hd]

theorem exponential_code (a : ℤ) {d : ℤ} (hd : 0 < d) :
    exponential a d = expLo ((a:ℝ)/d) := by
  have he : a*den/(d*1024) = round ((a:ℝ)/d/1024) := by
    rw [fixed_fraction a (by positivity : 0 < d*1024),Int.cast_mul,Int.cast_ofNat,div_div]
  rw [scale_code] at he
  simp only [exponential,he,fold_code,squares_code,scale_code,expLo,eval43]

theorem sample_code : samples=nodes := by decide +kernel

end Wits.Gaussian.Reference.Rule
