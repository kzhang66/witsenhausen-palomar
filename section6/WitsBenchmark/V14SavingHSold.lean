/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingAWave
public import WitsBenchmark.V14SavingHCredit
public import WitsBenchmark.V14SavingToKnot
public import WitsBenchmark.V14SavingTaxDef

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

theorem financed (hp : paidTo 613) {k j : ℕ} (hk : 22 ≤ k) (hu : k ≤ 24)
    (hj : 194 ≤ j) : inHand k j := by
  by_cases hl : j < 613
  · obtain ⟨he,hf,hg⟩ := hp j hj hl
    rcases show k = 22 ∨ k = 23 ∨ k = 24 by omega with rfl|rfl|rfl <;> assumption
  exact Or.inl (if_pos (Nat.le_of_not_lt hl))

theorem lower_price (hp : paidTo 613) {d k j m : ℕ} (hk : 22 ≤ k) (hu : k ≤ 24)
    (hf : fineCheck d k j m) :
    ∃ t > 0, (m:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j := by
  by_cases hj : j < 194
  · have hh : waveOK j (cosLo j) (sinLo j) := true_angles ⟨j,hj⟩
    have ha := angle_grid hj hh (by omega : k ≤ 34) (hf.1 hj)
    refine ⟨1,one_pos,le_max_of_le_right ?_⟩
    rw [if_pos hj]
    exact le_max_of_le_right ha
  exact credit_lower hu (financed hp hk hu (by omega)) (hf.2 (by omega))

theorem valid_taxes (hp : paidTo 613) (hs : ∀ r < 66, sold r) : ValidTaxes := by
  intro r hr j hj
  obtain ⟨b,hb⟩ := hs r hr
  unfold sale at hb
  have hh : priceOK r j (pivot b j) := of_decide_eq_true (inspect_spec _ hb hj)
  exact ⟨_,_,hh.1,lower_price hp (by omega) (by omega) hh.2⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
