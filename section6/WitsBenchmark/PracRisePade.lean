/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseRaw
public import WitsBenchmark.PracRiseShift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {q x₀ m₀ d₀ : ℤ}
def point (x : ℤ) := (x:ℝ)/5000000000
def read (x : ℤ) := (x:ℝ)/10000
def val (x : ℤ) := (x:ℝ)/1000000000

theorem ratio_p (q : ℤ) : (P q:ℝ)=20000000000^5*numP (point q / 4) := by
  unfold P den point numP
  push_cast;ring

theorem ratio_q (q : ℤ) : (Q q:ℝ)=20000000000^5*denP (point q / 4) := by
  unfold Q den point denP
  push_cast;ring

theorem ratio_pos (q : ℤ) : 0 < (Q q:ℝ) := by
  rw [ratio_q]
  exact mul_pos (by norm_num) (den_pos _)

theorem num_pos (h : -12 ≤ point q) : 0 < (P q:ℝ) := by
  rw [ratio_p]
  apply mul_pos (by norm_num)
  let t := point q / 4 + 3
  have ht : 0 ≤ t := by unfold t;linarith only [h]
  rw [show numP (point q / 4) = 2502+1605*t+480*t^2+90*t^3+10*t^4+t^5 by
    unfold numP t;ring]
  positivity

theorem exp_lower (q : ℤ) :
    ((max 0 (P q):ℤ):ℝ)^4 ≤ exp (point q)*(Q q:ℝ)^4 := by
  have he : ((max 0 (P q):ℤ):ℝ) ≤ exp (point q/4)*(Q q:ℝ) := by
    rw [Int.cast_max,Int.cast_zero]
    apply max_le (mul_nonneg (Real.exp_pos _).le (ratio_pos q).le)
    rw [ratio_p,ratio_q,← mul_assoc,mul_comm (exp _),mul_assoc]
    exact mul_le_mul_of_nonneg_left (pade_bound _) (by positivity)
  have hh := pow_le_pow_left₀ (by positivity) he 4
  rw [mul_pow,← Real.exp_nat_mul,show ((4:ℕ):ℝ)*(point q/4)=point q by push_cast;ring] at hh
  exact hh

theorem exp_higher (h : point q ≤ 12) :
    exp (point q)*(P (-q):ℝ)^4 ≤ (Q (-q):ℝ)^4 := by
  have hg : point (-q) = -point q := by simp [point,neg_div]
  have hp := num_pos (q:=-q) (by linarith only [hg,h])
  have hu := exp_lower (-q)
  rw [Int.cast_max,Int.cast_zero,max_eq_right hp.le,hg,Real.exp_neg,le_inv_mul_iff₀ (Real.exp_pos _)] at hu
  exact hu

end Wits.Gaussian.Local.Low.Rise
