/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingTangent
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

theorem certifyMax {d k w a : ℕ} (h : ConvexRow d k w) (ha : a ≤ 320)
    {M : ℕ → ℕ} (ht : ∀ j < 800, ∃ i, tangency w j i (M j)) :
    winningScore (fun j => (M j:ℤ)) a ≤ (uz w a:ℤ) := by
  let B := fun j => (M j:ℤ)
  let J := bisect B 321 0 321 0 799 a
  have hj : J ≤ 799 := (exact_integer B ha).1.2.1
  obtain ⟨i,hi⟩ := ht J (by omega)
  have hh := tangent_global h hi ha
  have h₀ : ((J:ℤ)+1)*a*40000 ≤ (uz w a:ℤ)+M J := by
    rw [show ((J:ℤ)+1)*a*40000=40000*((J:ℤ)+1)*a by ring]
    exact_mod_cast hh
  exact max_le (Int.ofNat_nonneg _) (sub_le_iff_le_add.mpr h₀)

def Taxed (d k w : ℕ) :=
  ∀ j < 800, ∃ i m, tangency w j i m ∧
    ∃ t > 0, (m:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j

theorem natural_curve {d k w : ℕ} (ht : Taxed d k w) :
    ∃ M : ℕ → ℕ, (∀ j < 800, ∃ i, tangency w j i (M j)) ∧
    (∀ j < 800, ∃ t > 0, (M j:ℝ)/10^9 ≤ savedLower (((k:ℝ)+1)/100) ((d:ℝ)/40) t j) := by
  choose! I M hx using ht
  exact ⟨M,fun j hj => ⟨I j,(hx j hj).1⟩,fun j hj => (hx j hj).2⟩

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
