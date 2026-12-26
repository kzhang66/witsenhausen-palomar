/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFees
public import WitsBenchmark.V14SavingDotExact
public import WitsBenchmark.V14SavingGaussianRange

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

variable {u₀ v₀ x₀ d₀ k₀ w₀ : ℕ}

theorem well (h : WellFormed x₀ u₀ v₀) {i : ℕ} (hi : i < 320) :
    column u₀ i = leftFee (x₀+i) ∧ column v₀ i = rightFee (x₀+i) ∧
    column u₀ i < wlim ∧ column v₀ i < wlim := by
  exact of_decide_eq_true (inspect_spec _ h.2.2 hi)

theorem cvx (h : ConvexRow d₀ k₀ w₀) {i : ℕ} (hi : i ≤ 320) :
    uz w₀ i < ulim ∧ ceiling d₀ k₀ i (uz w₀ i) ∧
    (i+2 ≤ 320 → 2*uz w₀ (i+1) ≤ uz w₀ i + uz w₀ (i+2)) := by
  unfold ConvexRow at h
  exact of_decide_eq_true (inspect_spec _ h (show i < 321 by omega))

theorem cols (h : WellFormed x₀ u₀ v₀) (hc : ConvexRow d₀ k₀ w₀) :
    (∑ i ∈ Finset.range 320, (leftFee (x₀+i)*uz w₀ i+rightFee (x₀+i)*uz w₀ (i+1))) ≤
      finalSum u₀ v₀ w₀ := by
  have h₁ := digit_bound_sum u₀ w₀ 320 h.1 (by decide)
    (fun i hi => (well h hi).2.2.1) (fun i hi => (cvx hc (i:=i) hi.le).1)
  have h₂ := digit_bound_sum v₀ w₀ 319 h.2.1 le_rfl
    (fun i hi => (well h hi).2.2.2) (fun i hi => by
      rw [show 319-i=320-(i+1) by omega]
      exact (cvx hc (i:=i+1) hi).1)
  unfold finalSum
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · apply le_trans _ h₁
    apply le_of_eq
    exact Finset.sum_congr rfl fun i hi => by rw [(well h (Finset.mem_range.mp hi)).1];rfl
  apply le_trans _ h₂
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i hi
  rw [(well h (Finset.mem_range.mp hi)).2.1,show 319-i=320-(i+1) by omega]
  rfl

theorem hats_pay (hp : p.σ=5) (hx : 160 ≤ x₀) (hx' : x₀ ≤ 295)
    (h : WellFormed x₀ u₀ v₀) (hc : ConvexRow d₀ k₀ w₀) :
    hats p (location x₀) (smooth w₀) 320 ≤ readQ (finalSum u₀ v₀ w₀)/1000000000 := by
  have h₁ : ((∑ i ∈ Finset.range 320,(leftFee (x₀+i)*uz w₀ i+rightFee (x₀+i)*uz w₀ (i+1)):ℕ):ℝ)
      ≤ finalSum u₀ v₀ w₀ := by exact_mod_cast cols h hc
  apply le_trans _ (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h₁ qpos.le)
    (show (0:ℝ) ≤ 1000000000 by norm_num))
  rw [Nat.cast_sum,Finset.sum_div,Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hu (j : ℕ) : 0 ≤ smooth w₀ j := by unfold smooth; positivity
  refine (hat_charge hp (hu _) (hu _) (probed (by omega) (by omega))
    (probed (by omega) (by omega)) (by omega)).trans ?_
  unfold smooth readQ
  push_cast
  exact le_of_eq (by ring)

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
