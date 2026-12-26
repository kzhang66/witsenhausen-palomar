/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeMatrixMirror_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
variable {s i : Bool} {j : Bin} {w z : Window} {e : ℝ}
def outward (w : Window) (s : Bool) := if s then w else reflected w

theorem zone_of (s : Bool) (w : Window) (x : ℝ) :
    x ∈ (outward w s).zone ↔ dir s x ∈ w.zone := by cases s <;> rfl

theorem density_of (s : Bool) (w : Window) (x : ℝ) :
    (outward w s).density x = w.density (dir s x) := by cases s <;> rfl

theorem mean_of (s : Bool) (w : Window) (x : ℝ) :
    (outward w s).upper x = w.upper (dir s x) := by cases s <;> rfl

theorem meas_zone (s : Bool) (hw : MeasurableSet w.zone) : MeasurableSet (outward w s).zone := by
  cases s
  · exact hw.preimage measurable_neg
  exact hw

theorem inside_obs {x : ℝ} (h : 0 < dir s x) : x ∈ obs s := by
  cases s
  · change 0 < -x at h
    exact not_lt.mpr (show x ≤ 0 by linarith only [h])
  exact h

/-- A single pair of bounds on [38,53] per physical side. No second
    posterior statement on [47,53] is needed. -/
def bands (s : Bool) (T : ℝ → ℝ) (i : Bool) :=
  ∀ x, dir s x ∈ Icc (38:ℝ) 53 →
    lowerDensity (rates i) (dir s x) ≤ innerObs classical TwoPass.D T x ∧
    signed s (innerFit classical TwoPass.D T) x ≤ upperMean (rates i) (dir s x)

theorem valid_both (h : bands s T i) :
    Valid s T (outward (lowWindow i) s) ∧ Valid s T (outward (highWindow i) s) := by
  have hl {x : ℝ} (hx : x ∈ (outward (lowWindow i) s).zone) :
      dir s x ∈ Icc (38:ℝ) 53 := (zone_of _ _ _).mp hx
  have hu {x : ℝ} (hx : x ∈ (outward (highWindow i) s).zone) :
      dir s x ∈ Icc (47:ℝ) 53 := (zone_of _ _ _).mp hx
  have hh {x : ℝ} (hx : x ∈ (outward (highWindow i) s).zone) :
      dir s x ∈ Icc (38:ℝ) 53 := ⟨le_trans (by norm_num : (38:ℝ) ≤ 47) (hu hx).1,(hu hx).2⟩
  constructor
  · refine ⟨meas_zone _ measurableSet_Icc,fun x hx => inside_obs (lt_of_lt_of_le
        (by norm_num : (0:ℝ)<38) (hl hx).1),?_,?_,?_⟩
    · intro x hx
      rw [density_of];exact low_pos i _
    · intro x hx
      rw [density_of];exact (h _ (hl hx)).1
    · intro x hx
      rw [mean_of];exact (h _ (hl hx)).2
  refine ⟨meas_zone _ measurableSet_Icc,fun x hx => inside_obs (lt_of_lt_of_le
      (by norm_num : (0:ℝ)<47) (hu hx).1),?_,?_,?_⟩
  · intro x hx
    rw [density_of]
    exact mul_nonneg (rates_ok i).1.le (phi_pos _ _).le
  · intro x hx
    rw [density_of]
    exact (high_le i _ (hu hx).1).1.trans (h _ (hh hx)).1
  · intro x hx
    rw [mean_of]
    exact (h _ (hh hx)).2.trans (high_le i _ (hu hx).1).2


end Wits.Gaussian.V14.RayProof
