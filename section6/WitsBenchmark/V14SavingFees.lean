/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingExactPoint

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

def smooth (w i : ℕ) := (uz w i:ℝ)/1000000000

theorem hat_charge {i x : ℕ} (hp : p.σ=5) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : cdfOK (x+i)) (h' : cdfOK (x+i+1)) (hi : x+i+1 ≤ 615) :
    hat p (location x) (knot i) (knot (i+1)) u v ≤
    readQ (leftFee (x+i))*u+readQ (rightFee (x+i))*v := by
  have hh := add_le_add (mul_le_mul_of_nonneg_right (left_bound hp h h' hi) hu)
    (mul_le_mul_of_nonneg_right (right_bound hp h h' hi) hv)
  have h₀ : location x + knot i = location (x+i) := by
    unfold location knot
    push_cast
    ring
  have h₁ : location x + knot (i+1) = location (x+i+1) := by
    unfold location knot
    push_cast
    ring
  have h₂ : knot (i+1)-knot i = (1:ℝ)/20 := by
    unfold knot
    push_cast
    ring
  refine le_trans (le_of_eq ?_) hh
  unfold hat
  dsimp only
  rw [h₀,h₁,h₂]
  unfold location
  push_cast
  ring

theorem last_bound {k x : ℕ} (hp : p.σ=5) (hx : x ≤ 295) (ht : cdfOK (x+320)) :
    after p (location x) (((k:ℝ)+1)/100) ≤ readQ (residue x k)/1000000000 := by
  have hd := (pdf_true hp (by omega) ht).2
  have he := (tail_true hp (by omega) ht).2
  have hx' : (x:ℝ) ≤ 295 := by exact_mod_cast hx
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ 320-(x:ℝ) by linarith)
  have h₂ := mul_le_mul_of_nonneg_left he
    (show (0:ℝ) ≤ 10000000*((k:ℝ)+1)+100000*(10000+(x:ℝ)^2) by positivity)
  have h₀ : location x + 16 = location (x+320) := by unfold location;push_cast;ring
  rw [after,h₀,residue,read_add]
  rw [← h₀] at h₁ h₂ ⊢
  unfold readQ location at *
  rw [Nat.cast_mul (m:=50000000*fHigh (x+320)),Nat.cast_sub (show x ≤ 320 by omega)]
  push_cast
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
