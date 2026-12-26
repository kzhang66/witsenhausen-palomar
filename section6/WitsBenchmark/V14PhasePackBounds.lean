/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14PhasePackLink
public import WitsBenchmark.V14PhasePackCap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Phase
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 3200
open Parameters

open V13.FixedPath

theorem scale430_strict : (0:ℤ) < d430 := by decide +kernel

theorem e7_bounded {a : ℤ} (ha : -(d430:ℤ) ≤ a ∧ a ≤ 0) :
    0 ≤ e7 a ∧ e7 a ≤ d430 := by
  have hh := horner_cap7 scale430_strict ha (phaseStage a) rfl (fun _ => rfl) 82 le_rfl
  exact squaring_cap7 scale430_strict (phaseSquare (phaseStage a 82)) hh
    (fun _ => rfl) 10

theorem initial_bounded (u : ℤ) (r : Bool) :
    (0 ≤ start7 (gap7 u r) ∧ start7 (gap7 u r) ≤ d430) ∧
    (0 ≤ ratio7 (gap7 u r) ∧ ratio7 (gap7 u r) ≤ d430) := by
  have hg : 0 ≤ gap7 u r ∧ gap7 u r ≤ d430 :=
    gap_cap7 (u*135) scale430_strict r
  obtain ⟨hs,hr⟩ := input_cap7 scale430_strict hg
  have hc : 0 ≤ (c430:ℤ) ∧ (c430:ℤ) ≤ d430 := by decide +kernel
  exact ⟨product_cap7 scale430_strict hc (e7_bounded hs),e7_bounded hr⟩

/-- Bounds for both integer factors at every likelihood step, even past
the finite window used in the computation. -/
theorem walk7_bounded (u : ℤ) (r : Bool) (j : ℕ) :
    (0 ≤ (walk7 u r j).1 ∧ (walk7 u r j).1 ≤ d430) ∧
    (0 ≤ (walk7 u r j).2 ∧ (walk7 u r j).2 ≤ d430) := by
  induction j with
  | zero => exact initial_bounded u r
  | succ j ih =>
    have hc : 0 ≤ attenuation ∧ attenuation ≤ d430 :=
      e7_bounded (by decide +kernel)
    exact ⟨product_cap7 scale430_strict ih.1 ih.2,
      product_cap7 scale430_strict ih.2 hc⟩

theorem weights7_bound (u : ℤ) (p : Directions) : coeffs7 u p ≤ full7 := by
  apply Int.ofNat_le.mp
  rw [coeffs7,A7_eq]
  exact (walk7_bounded u p.1 p.2.val).1.2

end Wits.Gaussian.V14.Phase
