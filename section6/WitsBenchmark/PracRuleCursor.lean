/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleAccount_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

variable {m : ℤ}

theorem drift_safe : Enclosed driftI (exp (-dx^2)) := by
  apply exp_under <;> norm_num [dx]

theorem kernel_step (m a : ℝ) : kernel m a * ratioR a = kernel m (a+dx) := by
  rw [kernel,ratioR,kernel,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem ratio_step_exact (a : ℝ) : ratioR a * exp (-dx^2) = ratioR (a+dx) := by
  rw [ratioR,ratioR,← Real.exp_add]
  congr 1
  ring

theorem cursor_safe (hm : 0 ≤ cents m) (ha : 0 ≤ a) (hb : a ≤ dx) (n : ℕ) :
    Enclosed (cursor m a n).1 (kernel (cents m) (a+n*dx)) ∧
    Enclosed (cursor m a n).2 (ratioR (a+n*dx)) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,cursor]
    exact kernel_start hm ha hb
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,← kernel_step,← ratio_step_exact]
    exact ⟨step_under ih.1 ih.2,step_under ih.2 drift_safe⟩

def lowerSite (U : ℤ) := (1040*U)/(S:ℤ)
def lowerGap (U : ℤ) := cents U-(lowerSite U:ℝ)/1040
def upperGap (U : ℤ) := ((lowerSite U:ℝ)+1)/1040-cents U

theorem lower_index (U : ℤ) : lowerSite U = ⌊1040*cents U⌋ := by
  rw [cents,← mul_div_assoc]
  have he : 1040*(U:ℝ)/(S:ℝ) = ((1040*U:ℤ):ℝ)/((S:ℤ):ℝ) := by push_cast;rfl
  rw [he,floor_divided (by norm_num [S] : 0 < (S:ℤ))]
  rfl

theorem bracket (U : ℤ) :
    (0 ≤ lowerGap U ∧ lowerGap U ≤ dx) ∧ (0 ≤ upperGap U ∧ upperGap U ≤ dx) := by
  have h1 := Int.floor_le (1040*cents U)
  have h2 := Int.lt_floor_add_one (1040*cents U)
  rw [lowerGap,upperGap,lower_index,dx]
  constructor <;> constructor <;> linarith only [h1,h2]

end Wits.Gaussian.Reference.Rule
