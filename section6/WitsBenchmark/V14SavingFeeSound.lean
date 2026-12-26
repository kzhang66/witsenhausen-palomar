/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingMultiplier

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

set_option exponentiation.threshold 2048
def asReal (c : ℤ) : ℝ := (c:ℝ)/(one64:ℝ)

theorem exponent_minor (j : ℕ) :
    (1024000+137*(j:ℝ))^512 ≤ 1024000^512 * exp (2.74*(j/40:ℝ)) := by
  let x : ℝ := 137*j/1024000
  have h := Real.add_one_le_exp x
  have h₀ : 0 ≤ x := by unfold x;positivity
  have hp := pow_le_pow_left₀ (by positivity) h 512
  rw [← Real.exp_nat_mul] at hp
  have he : (512:ℕ)*x = 2.74*(j/40:ℝ) := by unfold x;norm_num;ring
  rw [he] at hp
  have h₁ : 1024000+137*(j:ℝ) = 1024000*(x+1) := by unfold x;ring
  rw [h₁,mul_pow]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem fee_sound {c : ℤ} {j : ℕ} (h : codeOK c j) :
    1/16 < asReal c ∧ asReal c < 1 ∧ exp (-2.74*(j/40:ℝ)) < asReal c := by
  have h₀ : 0 < (one64:ℝ) := by unfold one64; positivity
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hm : (one64:ℝ) < 16*(c:ℝ) := by exact_mod_cast h₁
  have hp : (c:ℝ) < (one64:ℝ) := by exact_mod_cast h₂
  have hc : 0 < (c:ℝ) := by linarith only [h₀,hm]
  have he : (one64:ℝ)*1024000^512 < (c:ℝ)*(1024000+137*(j:ℝ))^512 := by exact_mod_cast h₃
  have h₄ := he.trans_le (mul_le_mul_of_nonneg_left (exponent_minor j) hc.le)
  rw [←mul_assoc (c:ℝ),mul_right_comm (c:ℝ)] at h₄
  unfold asReal
  refine ⟨(lt_div_iff₀ h₀).mpr (by linarith), (div_lt_iff₀ h₀).mpr (by linarith),?_⟩
  rw [neg_mul,Real.exp_neg,←one_div,div_lt_div_iff₀ (Real.exp_pos _) h₀,one_mul]
  exact lt_of_mul_lt_mul_right h₄ (by positivity)

theorem gap_covers {m : ℕ} (hm : 35 ≤ m) (hm' : m ≤ 104) (h : m ≤ 56 ∨ m%2=0) :
    ∃ i : Fin 46, gapIndex i = m := by
  by_cases hx : m ≤ 56
  · exact ⟨⟨m-35,by omega⟩,by unfold gapIndex;simp;split_ifs <;> omega⟩
  exact ⟨⟨22+(m-58)/2,by omega⟩,by unfold gapIndex;simp;omega⟩

end Wits.Gaussian.V14.Saving
