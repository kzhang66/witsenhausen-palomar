/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracDProfile_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Numbers
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

theorem base_value {r : ℕ} (hr : r ≤ 35) :
    (baseD r:ℝ) = 59049*(1+25*coeff (r/100)) := by
  rw [baseD,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hr,coeff]
  push_cast
  ring

theorem clipped_value {r : ℕ} (hr : r ≤ 35) (j : ℕ) :
    clippedD (r/100) (j/25) = (numeratorD r j:ℝ)/(divisorD r:ℝ) := by
  have h1 : (0:ℝ) < baseD r := by exact_mod_cast base_pos r
  have h2 : (0:ℝ) < divisorD r := by unfold divisorD;push_cast;positivity
  have hh : (0:ℝ) < 1+25*coeff (r/100) := by linarith only [base_value hr,h1]
  have h3 : vertex (r/100) (j/25)*divisorD r = 10*(j:ℝ)*59049 := by
    rw [vertex,divisorD,Nat.cast_mul,base_value hr]
    push_cast;field_simp;ring
  have h4 : 0.972*(divisorD r:ℝ) = 243*(baseD r:ℝ) := by
    rw [divisorD];push_cast;ring
  rw [eq_div_iff h2.ne',clippedD,numeratorD]
  push_cast
  rcases le_total 0.972 (vertex (r/100) (j/25)) with h|h
  · rw [min_eq_left h,h4,min_eq_left (by linarith only [mul_le_mul_of_nonneg_right h h2.le,h3,h4] :
      (243:ℝ)*baseD r ≤ 10*j*59049)]
  rw [min_eq_right h,h3,min_eq_right (by linarith only [mul_le_mul_of_nonneg_right h h2.le,h3,h4] :
    10*(j:ℝ)*59049 ≤ 243*baseD r)]

theorem delta_value (r j : ℕ) :
    (j:ℝ)/25-(numeratorD r j:ℝ)/(divisorD r:ℝ) = (stepD r j:ℝ)/(divisorD r:ℝ) := by
  have h1 : (0:ℝ) < baseD r := by exact_mod_cast base_pos r
  rw [stepD,Nat.cast_sub (step_nonneg r j),divisorD]
  push_cast
  field_simp
  ring

theorem integerD {r : ℕ} (hr : r ≤ 35) (j : ℕ) :
    profileD (r/100) (j/25) = (rawD r j:ℝ)/(normalD r:ℝ) := by
  have h1 : (0:ℝ) < divisorD r := by
    have h2 : (0:ℝ) < baseD r := by exact_mod_cast base_pos r
    unfold divisorD;push_cast;positivity
  have h2 : (r:ℝ) ≤ 35 := by exact_mod_cast hr
  rw [exactD (by linarith) (by positivity),clipped_value hr,quadratic,delta_value,rawD,normalD]
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hr]
  push_cast
  field_simp
  ring

end Wits.Gaussian.Local.Numbers
