/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAARay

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

theorem ray_error (hz : z ∈ Icc (0:ℝ) (1/135)) (n : ℕ) :
    val430 (ray430 z n) ∈ Icc (0:ℝ) 1 ∧
    |val430 (ray430 z n)-gauss (z+n/135)| ≤ ((n:ℝ)+2)^2*5120*eps430 := by
  induction n with
  | zero =>
    rw [ray430,Nat.cast_zero,zero_div,add_zero]
    exact ⟨(start_error hz).1,(start_error hz).2.trans (by linarith only [eps430_pos])⟩
  | succ n ih =>
    have he := ratio_error hz n
    have hz' : 0 ≤ z+n/135 := add_nonneg hz.1 (by positivity)
    obtain ⟨h1,h2⟩ := prod430_bound ih.1 he.1 (gauss (z+n/135)) (ratio_unit hz')
    rw [ray430,Nat.cast_succ,add_div,←add_assoc,gaussian_step]
    refine ⟨h1,h2.trans ?_⟩
    linarith only [ih.2,he.2,eps430_pos,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) eps430_pos.le]

theorem ray_budget (hz : z ∈ Icc (0:ℝ) (1/135)) {n : ℕ} (hn : n ≤ 23*135) :
    |val430 (ray430 z n)-gauss (z+n/135)| ≤ 5*10^10*eps430 := by
  refine (ray_error hz n).2.trans (mul_le_mul_of_nonneg_right ?_ eps430_pos.le)
  have hi : (n:ℝ) ≤ 23*135 := by exact_mod_cast hn
  nlinarith [Nat.cast_nonneg (α:=ℝ) n]

set_option exponentiation.threshold 2000 in
private theorem last_step : (0.3989422804014328:ℝ)*((2.718:ℝ)^264)⁻¹ < 1/10^115 := by
  have h : ((3989422804014328*10^115*1000^264:ℕ):ℝ) < ((10^16*2718^264:ℕ):ℝ) := Nat.cast_lt.mpr (by decide +kernel)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [show (2.718:ℝ) = 2718/1000 by norm_num,show (0.3989422804014328:ℝ) = 3989422804014328/10^16 by norm_num,
    div_pow,inv_div,div_mul_div_comm,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm]
  exact h

set_option exponentiation.threshold 2000 in
theorem phase_omitted (hz : 23-eps430 ≤ |z|) : gauss z < 1/10^115 := by
  have hu : -(z^2/2) ≤ -(264:ℝ) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22.99)
      (show (22.99:ℝ) ≤ |z| by linarith only [hz,eps430_tiny]) 2
    rw [sq_abs] at h
    linarith only [h]
  rw [gauss]
  refine (mul_le_mul normal_hull.2.le (Real.exp_le_exp.mpr hu) (by positivity)
    (by norm_num)).trans_lt ?_
  rw [Real.exp_neg]
  refine (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
    (show (2.718:ℝ)^264 ≤ Real.exp 264 by simpa using exp_lower_nat 264)) (by norm_num)).trans_lt ?_
  exact last_step

end Wits.Gaussian.V13.FixedPath
