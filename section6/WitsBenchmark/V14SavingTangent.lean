/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingScoreDef
public import WitsBenchmark.V14SavingKnotCode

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

variable {w₀ j₀ q i d₀ k₀ : ℕ}

theorem convex_step (h : ConvexRow d₀ k₀ w₀) (i : ℕ) (hi : i+2 ≤ 320) :
    2*uz w₀ (i+1) ≤ uz w₀ i + uz w₀ (i+2) := by
  unfold ConvexRow at h
  have hh := of_decide_eq_true (inspect_spec _ h (show i<321 by omega))
  exact hh.2.2 hi

theorem all_left (h : ConvexRow d₀ k₀ w₀) (hi : i ≤ 320)
    (hl : i=0 ∨ uz w₀ i ≤ uz w₀ (i-1)+q) (j : ℕ) (hj : j < i) :
    uz w₀ (j+1) ≤ uz w₀ j+q := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hx : uz w₀ (i+1) ≤ uz w₀ i + q := hl.resolve_left (by omega)
    by_cases hj' : j=i
    · subst j;exact hx
    apply ih (by omega) _ (by omega)
    cases i with
    | zero => exact Or.inl rfl
    | succ i =>
      right
      rw [Nat.succ_sub_one]
      have hh := convex_step h i hi
      change uz w₀ (i+2) ≤ uz w₀ (i+1) + q at hx
      change uz w₀ (i+1) ≤ uz w₀ i + q
      omega

theorem all_right (h : ConvexRow d₀ k₀ w₀)
    (hr : i=320 ∨ uz w₀ i+q ≤ uz w₀ (i+1))
    (j : ℕ) (hj : i ≤ j) (hj' : j < 320) :
    uz w₀ j+q ≤ uz w₀ (j+1) := by
  induction j,hj using Nat.le_induction with
  | base => exact hr.resolve_left (by omega)
  | succ j _ ih =>
    have hh := convex_step h j hj'
    have hh' := ih (by omega)
    change uz w₀ (j+1)+q ≤ uz w₀ (j+2)
    omega

set_option maxRecDepth 200000 in
theorem tangent_global {r a : ℕ} (h : ConvexRow d₀ k₀ w₀) (ht : tangency w₀ j₀ i r)
    (ha : a ≤ 320) : 40000*(j₀+1)*a ≤ uz w₀ a+r := by
  obtain ⟨hi,hl,hr,h₀⟩ := ht
  rcases le_total i a with he|he
  · induction a,he using Nat.le_induction with
    | base => exact h₀
    | succ a he ih =>
      have h₁ := all_right h hr a he ha
      have h₂ := ih (by omega)
      rw [Nat.mul_succ]
      omega
  clear hr
  induction i with
  | zero => rw [show a=0 by omega];simp
  | succ i ih =>
    by_cases he' : a=i+1
    · rwa [he']
    have h₁ := all_left h hi hl i (by omega)
    apply ih (by omega) _ _ (by omega)
    · rcases i with _|i
      · exact Or.inl rfl
      exact Or.inr (all_left h hi hl i (by omega))
    · rw [Nat.mul_succ] at h₀
      omega

end Acc
end Hard.Price
end Wits.Gaussian.V14.Saving
