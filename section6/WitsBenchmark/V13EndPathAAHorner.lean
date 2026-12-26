/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAAt5_M
public import WitsBenchmark.PracHorner

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

open Local.Numbers (partialSum tailValue next_value)

def phaseStage (a : ℤ) : ℕ → ℤ
  | 0 => d430
  | j+1 => d430 + a*phaseStage a j/(((82-j:ℕ):ℤ)*(d430:ℤ))

def exactStage (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => 1+exactStage x j*x/((82-j:ℕ):ℝ)

theorem phaseStage_identity (x : ℝ) (j n : ℕ) (he : n+j=82) :
    tailValue x n (exactStage x j) = tailValue x 82 1 := by
  induction j generalizing n with
  | zero => rw [show n=82 by omega,exactStage]
  | succ j ih =>
    rw [exactStage,show 82-j=n+1 by omega,←next_value]
    exact ih _ (by omega)

theorem phaseStage_exact (x : ℝ) : exactStage x 82 = partialExp x 83 := by
  have ht := phaseStage_identity x 82 0 rfl
  simp only [tailValue,partialSum,Finset.range_zero,Finset.sum_empty,Nat.factorial_zero,
    Nat.cast_one,pow_zero,div_one,one_mul,zero_add,mul_one] at ht
  rw [ht,partialExp,show 83=82+1 by rfl,Finset.sum_range_succ _ 82]

theorem phaseStage_step (a : ℤ) (j : ℕ) (hj : j < 82) :
    val430 (phaseStage a (j+1)) =
      1+val430 (sf430 (val430 a*val430 (phaseStage a j)/((82-j:ℕ):ℝ))) := by
  have hs := d430_pos
  have hn : 0 < (82-j:ℕ) := by omega
  have hb : (0:ℤ) < ((82-j:ℕ):ℤ)*(d430:ℤ) := by
    have : (0:ℤ) < d430 := by norm_num [d430]
    exact mul_pos (by exact_mod_cast hn) this
  have he : val430 a*val430 (phaseStage a j)/((82-j:ℕ):ℝ)*d430 =
      ((a*phaseStage a j:ℤ):ℝ)/((((82-j:ℕ):ℤ)*(d430:ℤ):ℤ):ℝ) := by
    unfold val430
    rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
    field_simp
  rw [phaseStage,sf430,he,floor_divided hb,val430,Int.cast_add,add_div,Int.cast_natCast,
    div_self hs.ne',val430]

end Wits.Gaussian.V13.FixedPath
