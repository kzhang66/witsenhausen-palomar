/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathYEnclosures
public import WitsBenchmark.V13EndPathYIdentity
public import WitsBenchmark.V13EndPathYCutTight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
  (h₀ : v 0 = 0) (h₇ : v 7 = 0) (h₁ : v 13 = 0)

def phaseResiduals (θ : ℝ) :=
    totalBody true true θ+1/10^33 ≤ 1.767/10^30 ∧
    totalCostTerm true true θ+1/10^33 ≤ 2.66/10^32

def allInclusions (θ : ℝ) (v : Fin 14 → ℝ) :=
    ∀ x ∈ Icc (0:ℝ) 1, ∀ a ∈ Icc (0:ℝ) x, Nonempty (NodeInclusion θ v x a)

theorem energy_limits (hi : allInclusions θ v) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) x) :
    responseEnergy θ v x a ≤ 0.000430*speedZero v^2 ∧
    0.0535*speedZero v^2 ≤ crossEnergy θ v x a := by
  obtain ⟨h⟩ := hi x hx a ha
  exact ⟨response_upper h,cross_lower h⟩

theorem response_norm (hi : allInclusions θ v) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
    fieldNorm (n:=12) (trialCells θ v) sourcePdf 1
      (gfield (n:=12) (trialCells θ v) sourcePdf 0.04 a) ≤
      Real.sqrt (0.000430*speedZero v^2) :=
  Real.sqrt_le_sqrt (energy_limits hi 1 (right_mem_Icc.mpr zero_le_one) a ha).1

include ht hv h₇ in
theorem comparison_of_inputs (hr : phaseResiduals θ) (hi : allInclusions θ v) :
    InnerBounds (trialCells θ v) sourcePdf 0.04 weights12 (speedZero v) rowLimit seamLimit := by
  obtain ⟨hrow,hseam⟩ := two_residuals ht hv h₇ hr.1 hr.2
  refine ⟨Real.sqrt_nonneg _,by norm_num [rowLimit],by norm_num [seamLimit],speed_insert θ v,
    real_density_ratio ht hv h₇,hseam,hrow,q_norm ht hv,?_,?_⟩
  · intro a ha
    have hh : 0 ≤ speedZero v := Real.sqrt_nonneg _
    refine (response_norm hi a ha).trans ?_
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [sq_nonneg (speedZero v)]⟩
  · intro x hx a ha
    exact le_trans (by linarith only [sq_nonneg (speedZero v)]) (energy_limits hi x hx a ha).2


end Wits.Gaussian.V13.FixedPath
