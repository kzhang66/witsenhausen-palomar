/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWeights
public import WitsBenchmark.PracBudget

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters TableBound
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def charged (z : ℝ) := exp (exponent 4.7 0 3.067) *
    excess (flux (2*4.7-1) (moved 4.7 0 3.067)) z

theorem charged_int :
    Integrable charged ∧ (∫ z, charged z) ≤ 67.1 := by
  have hp : (0:ℝ) < 2*4.7-1 := by norm_num
  have hu := slope_floor
  have ht : (sqrt (2*4.7-1))⁻¹ ≤ 1/2.898 := by
    rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) hu
  obtain ⟨hi,he⟩ := flux_mass hp (moved 4.7 0 3.067)
  have c0 := cut_bound hp (by unfold moved;norm_num at hu ⊢;linarith only [hu] :
    4.1 ≤ sqrt (2*4.7-1)*(moved 4.7 0 3.067-2)) guardQ0
  have c1 := cut_bound hp (by unfold moved;norm_num at hu ⊢;linarith only [hu] :
    3.4 ≤ sqrt (2*4.7-1)*(moved 4.7 0 3.067-2.25)) guardQ1
  have c2 := cut_bound hp (by unfold moved;norm_num at hu ⊢;linarith only [hu] :
    2.98 ≤ sqrt (2*4.7-1)*(moved 4.7 0 3.067-2.4)) guardQ2
  have c3 := cut_bound hp (by unfold moved;norm_num at hu ⊢;linarith only [hu] :
    2.4 ≤ sqrt (2*4.7-1)*(moved 4.7 0 3.067-2.6)) guardQ3
  have c4 := cut_bound hp (by unfold moved;norm_num at hu ⊢;linarith only [hu] :
    1.82 ≤ sqrt (2*4.7-1)*(moved 4.7 0 3.067-2.8)) guardQ4
  refine ⟨(excess_int hi).const_mul _,?_⟩
  unfold charged
  rw [integral_const_mul,excess_sum hi,he]
  refine le_trans (b := exp (exponent 4.7 0 3.067)*0.3473) (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) ?_
  · linarith only [ht,c0,c1,c2,c3,c4]
  linarith only [load_limit]

theorem excess_nn (hn : ∀ z, 0 ≤ f z) (z : ℝ) : 0 ≤ excess f z := by
  unfold excess
  have hi (a : ℝ) : 0 ≤ (Iic a).indicator f z := by
    by_cases hz : z ∈ Iic a
    · rw [indicator_of_mem hz];exact hn z
    rw [indicator_of_notMem hz]
  have h1 := hi 2
  have h2 := hi 2.25
  have h3 := hi 2.4
  have h4 := hi 2.6
  have h5 := hi 2.8
  linarith [hn z]

theorem pair_line (hr : 0 < r) (s d z : ℝ) :
    2*s*d*(Ioi 0).indicator signal z - s^2*charged z - s^2/r*(signal z^2/φ d z) ≤
    (Ioi 0).indicator (account h 0) z * bell z + r*((d-h z)^2*φ d z) := by
  have he := phi_pos d z
  by_cases hz : 0 < z
  · rw [indicator_of_mem (mem_Ioi.mpr hz),indicator_of_mem (mem_Ioi.mpr hz),account,
      zero_add,sub_zero]
    have h0 := (ladder_pos z).1
    have h1 := weighted_square h0 (phi_pos 0 z) (signal z) s (h z)
    have h2 := weighted_square hr he (signal z) s (d-h z)
    have h3 : signal z^2/φ 0 z/ladder z ≤ charged z := by
      rw [signal,flux_square (by norm_num : (0:ℝ)<2*4.7-1),charged,mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply excess_bound _ hz
      have := norm_pos
      unfold flux
      positivity
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
    rw [← mul_div_assoc,← mul_div_assoc] at h4
    rw [div_mul_eq_mul_div] at h1
    rw [← mul_div_assoc (s^2)] at h1
    change 2*s*h z*signal z-s^2*signal z^2/φ 0 z/ladder z ≤
      ladder z*(h z^2*bell z) at h1
    linarith only [h1,h2,h4]
  rw [indicator_of_notMem (mt mem_Ioi.mp hz),indicator_of_notMem (mt mem_Ioi.mp hz),
    mul_zero,zero_mul]
  have h1 : 0 ≤ charged z := by
    unfold charged
    refine mul_nonneg (Real.exp_pos _).le (excess_nn (fun y => ?_) z)
    have := norm_pos
    unfold flux
    positivity
  have h2 := mul_nonneg (sq_nonneg s) h1
  have h3 : 0 ≤ s^2/r*(signal z^2/φ d z) := by positivity
  have h4 : 0 ≤ r*((d-h z)^2*φ d z) := by positivity
  linarith only [h2,h3,h4]

end Wits.Gaussian.Local.Low
