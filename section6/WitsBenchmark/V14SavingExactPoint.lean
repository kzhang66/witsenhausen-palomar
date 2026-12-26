/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingTailsExact
public import WitsBenchmark.V14SavingPureDots

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ α β : ℝ}

namespace Hard.Price
namespace Acc

open Central

theorem left_bound {i : ℕ} (hp : p.σ=5) (h : cdfOK i) (h' : cdfOK (i+1)) (hi : i+1 ≤ 615) :
    ((i:ℝ)+1)*(Geo.tail p (location i)-Geo.tail p (location (i+1))) -
      500*(dens p (location i)-dens p (location (i+1))) ≤ readQ (leftFee i) := by
  have h₁ := (pdf_true hp (by omega) h).1
  have h₂ := (pdf_true hp hi h').2
  have h₃ := (tail_true hp (by omega) h).2
  have h₄ := (tail_true hp hi h').1
  unfold leftFee
  rw [read_sub,read_add,read_add]
  apply le_trans _ (le_max_left _ _)
  have h₅ : (0:ℝ) ≤ (i:ℝ)+1 := by positivity
  have h₆ := mul_le_mul_of_nonneg_left h₃ h₅
  have h₇ := mul_le_mul_of_nonneg_left h₄ h₅
  unfold readQ at *
  push_cast
  simp only [mul_div_assoc]
  linarith only [h₁,h₂,h₆,h₇]

theorem right_bound {i : ℕ} (hp : p.σ=5) (h : cdfOK i) (h' : cdfOK (i+1)) (hi : i+1 ≤ 615) :
    500*(dens p (location i)-dens p (location (i+1))) -
      i*(Geo.tail p (location i)-Geo.tail p (location (i+1))) ≤ readQ (rightFee i) := by
  have h₁ := (pdf_true hp (by omega) h).2
  have h₂ := (pdf_true hp hi h').1
  have h₃ := (tail_true hp (by omega) h).1
  have h₄ := (tail_true hp hi h').2
  unfold rightFee
  rw [read_sub,read_add,read_add]
  apply le_trans _ (le_max_left _ _)
  have h₅ : (0:ℝ) ≤ i := by positivity
  have h₆ := mul_le_mul_of_nonneg_left h₃ h₅
  have h₇ := mul_le_mul_of_nonneg_left h₄ h₅
  unfold readQ at *
  push_cast
  simp only [mul_div_assoc]
  linarith only [h₁,h₂,h₆,h₇]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
