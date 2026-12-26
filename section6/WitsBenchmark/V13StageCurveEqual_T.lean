/- Part of the Lean 4.36 version of the v14 development. -/
module
public import Wits.V13FiniteLog
public import Wits.ClipError
public import Wits.V11SwapAverage
public import Wits.BoxConclusions
public import Wits.FineWeight
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import WitsBenchmark.PracTilt

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
noncomputable section
namespace Wits.Gaussian.V13.Expansion
open Parameters Wide Transfer Trace Gain
open Real (log exp)
set_option maxHeartbeats 1700000
set_option maxRecDepth 3800
variable {p : Parameters} {w x y a b d c u v t s k r h z η : ℝ} {T S : ℝ → ℝ}
variable {P : ℕ → Parameters} {A : ℕ → ℝ} {U H : ℕ → ℝ → ℝ}
open Central
variable {α δ l m q : ℝ} {f g : ℝ → ℝ} {n : ℕ} {G : Set ℝ} {C : Finset ℝ}
open Local.Low
variable {B L M ε γ : ℝ} {h₀ : ℝ → ℝ}

theorem left_opt (ht : T ∈ p.canonical) (r : ℝ) :
    Opt (p.k^2) (R (p.fit T)) r (leftSignal T r) := by
  intro z
  exact (p.branch_conditions ht r).2.le.trans ((Remote.canonical_policy ht).opt r z)


end Wits.Gaussian.V13.Expansion
