/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingBisect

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

def winningScore (B : ℕ → ℤ) (i : ℕ) :=
  max 0 (score B i (bisect B 321 0 321 0 799 i))

theorem price_to_integer {B : ℕ → ℤ} {i j : ℕ} (hi : i ≤ 320) (hj : j < 800) :
    0.08*knot i*step (j+1)-(B j:ℝ)/10^9 ≤ (winningScore B i : ℝ)/10^9 := by
  rw [←scale_score]
  have h := (exact_integer B hi).1.2.2 j (Nat.zero_le _) (by omega)
  have hh : score B i j ≤ winningScore B i := h.trans (le_max_right _ _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

theorem price_to_knot {i : ℕ} (hi : i ≤ 320) (B : ℕ → ℤ)
    (ht : ∀ x, Wits.Opt 0.04 f x (T x)) (hu : Wits.Opt 0.04 f r u)
    (hf : ∀ x, 0 ≤ f x) (hd : d ≤ u-r) (hv : f u ≤ V)
    (hB : ∀ j < 800, ∀ e ∈ Icc (step j) (step (j+1)), (B j:ℝ)/10^9 ≤ C f r u e) :
    A f T r u (knot i) ≤ max ((winningScore B i:ℝ)/10^9) (far V d (knot i)) := by
  refine knot_bound ht hu hf hd hv (by unfold knot;positivity) (fun j => (B j:ℝ)/10^9)
    hB (fun j hj => (price_to_integer hi hj).trans (le_max_left _ _)) (le_max_right _ _)

theorem price_to_slope {i j : ℕ} (hj : 2*i ≤ j) (hd : (j:ℝ)/40 ≤ u-r) (hw : 0 ≤ w)
    (ha : ∀ s ∈ Icc (0:ℝ) (u-r+w), A f T r u s ≤ 0.04*0.087*s^2) :
    A f T r u (knot i) ≤ 0.04*0.087*(knot i)^2 := by
  have hh : 2*(i:ℝ) ≤ j := by exact_mod_cast hj
  apply ha
  unfold knot
  exact ⟨by positivity,by linarith⟩

end Wits.Gaussian.V14.Saving
