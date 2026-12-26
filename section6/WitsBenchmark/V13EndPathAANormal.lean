/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAAt5_M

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

def radicand430 : ℝ := (d430:ℝ)^2/(2*(pi430+rad430))
def normalizer430 := Nat.sqrt ⌊radicand430⌋₊

set_option exponentiation.threshold 1000 in
theorem phase_radicand :
    (c430:ℝ)^2 ≤ radicand430 ∧ radicand430 < ((c430:ℝ)+1)^2 ∧
    (d430:ℝ)^2 < ((c430:ℝ)+2)^2*(2*(pi430-rad430)) := by
  norm_num [radicand430,pi430,rad430,atan430_5,atan430_239,d430,c430]

theorem normalizer430_eq : normalizer430 = c430 := by
  obtain ⟨hl,hu,_⟩ := phase_radicand
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [normalizer430,Nat.sqrt_lt,Nat.floor_lt ((sq_nonneg _).trans hl)]
    simpa only [Nat.cast_mul,Nat.cast_succ,pow_two] using hu
  rw [normalizer430,←not_lt,Nat.sqrt_lt,not_lt]
  exact Nat.le_floor (by simpa only [Nat.cast_mul,pow_two] using hl)

theorem normalizer430_bounds :
    (c430:ℝ) ≤ d430*unitFactor ∧ (d430:ℝ)*unitFactor ≤ c430+2 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  have hu := Real.pi_pos.trans_le pi430_bounds.2
  have hr := phase_radicand
  rw [unitFactor,← div_eq_mul_inv]
  constructor
  · rw [le_div_iff₀ hp]
    apply le_of_sq_le_sq _ d430_pos.le
    rw [mul_pow,hs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left pi430_bounds.2 (by norm_num))
      (sq_nonneg _)).trans ((le_div_iff₀ (by positivity : 0 < 2*(pi430+rad430))).mp hr.1)
  rw [div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hs]
  exact hr.2.2.le.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left pi430_bounds.1 (by norm_num)) (sq_nonneg _))

set_option exponentiation.threshold 1000 in
theorem phase_constant : val430 normalizer430 ∈ Icc (0:ℝ) 1 ∧
    |val430 normalizer430-unitFactor| ≤ 2*eps430 := by
  rw [normalizer430_eq]
  obtain ⟨hl,hu⟩ := normalizer430_bounds
  have hh : val430 c430 ≤ unitFactor := by
    rw [val430,div_le_iff₀ d430_pos,mul_comm]
    exact hl
  refine ⟨⟨by norm_num [val430,d430,c430],hh.trans (by linarith only [normal_hull.2])⟩,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub,sub_le_iff_le_add,val430,eps430,
    ← mul_div_assoc,mul_one,←add_div,le_div_iff₀ d430_pos,mul_comm,add_comm]
  exact hu

end Wits.Gaussian.V13.FixedPath
