/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingPurePieces
public import WitsBenchmark.V14SavingLinear
public import WitsBenchmark.V14SavingTrialSum
public import WitsBenchmark.V14SavingCaps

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

variable {F : ℕ → ℕ × ℕ}

theorem mass_equal (m l j c : ℕ) (F : ℕ → ℕ × ℕ) :
    upperMass (fun i => readQ (bellNode i)) (fun i => readQ (rate m l j c F i)) =
    1/200*readQ (blockTotal (spread m l j c F) 2000)/Q := by
  rw [block_eval,Finset.mul_sum,Finset.sum_div,upperMass]
  apply Finset.sum_congr rfl
  intro i _
  simp only [readQ,spread,Nat.cast_mul]
  ring

theorem enough {s j p : ℕ} (hf : fits p j s) :
    (1:ℝ)/200*readQ s/Q+1/10^6*((j:ℝ)/40) ≤ asDyadic p := by
  have hh : 200000*(s:ℝ)*scale + j*(scale:ℝ)*Q*Q ≤ 40000000*(p:ℝ)*Q*Q := by
    unfold fits at hf
    exact_mod_cast hf
  rw [read_scale,readQ]
  have hq := qpos
  have hp : 0 < (scale:ℝ) := by norm_num [scale]
  rw [show (1:ℝ)/200*((s:ℝ)/Q)/Q + 1/10^6*((j:ℝ)/40) =
      (200000*(s:ℝ)+j*(Q:ℝ)*Q)/(40000000*(Q:ℝ)*Q) by field_simp;ring,div_le_div_iff₀ (by positivity) hp]
  linarith only [hh]

theorem mass_pay {m l p j c : ℕ} (h : Priced m l p j c F) :
    upperMass (fun i => readQ (bellNode i)) (fun i => readQ (rate m l j c F i)) +
      1/10^6*((j:ℝ)/40) ≤ asDyadic p := by
  rw [mass_equal]
  exact enough h.2

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
