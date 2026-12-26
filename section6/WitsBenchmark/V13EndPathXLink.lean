/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXLimits
public import WitsBenchmark.V13EndPathKLiteral
public import WitsBenchmark.V13EndPathKSwitch

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
def actualV (θ : ℝ) (v : Fin 14 → ℝ) := Real.sqrt (velSq (trialCells θ v)
    (switchWeight (n:=12) (trialCells θ v) sourcePdf 0))
def actualW (θ : ℝ) (v : Fin 14 → ℝ) (T : ℝ → ℝ) := Real.sqrt (travelSq θ v T)
def actualL (θ : ℝ) (v : Fin 14 → ℝ) := fitted (trialCells θ v) sourcePdf 0.04

theorem actualV_square (θ : ℝ) (v : Fin 14 → ℝ) :
    velSq (trialCells θ v) (switchWeight (n:=12) (trialCells θ v) sourcePdf 0) =
    actualV θ v^2 := by
  rw [actualV,Real.sq_sqrt]
  · unfold velSq
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sourcePdf_pos _).le (sq_nonneg _)

theorem actual_split (θ : ℝ) (v : Fin 14 → ℝ) :
    combined θ v = joinedMeasure (n:=12) (trialCells θ v) sourcePdf 1 := by
  unfold combined joinedMeasure
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [indexed,localSource,switchSet,displaced,labelled,left,right,cut,trialCells,one_mul]

theorem actual_profile (θ : ℝ) (v : Fin 14 → ℝ) :
    signalAt (n:=12) (trialCells θ v) 1 = realStart θ v := by
  funext p
  simp only [signalAt,val,trialCells,realStart,raised,one_mul]

theorem physical_direction (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (hm : Measurable T) (ha : permitted θ v T L) :
    -2*actualW θ v T * fieldNorm (n:=12) (trialCells θ v) sourcePdf 1
        (Gfield (n:=12) (trialCells θ v) sourcePdf 0.04 1) ≤
      deriv (physicalF θ v T) 0 := by
  letI : IsFiniteMeasure (α:=Fin (12+1) × ℝ) (combined θ v) := combinedFinite θ v
  obtain ⟨h,h'⟩ := path_data ht hv hm ha
  have he := at_fixed_cut sourcePdf_cont sourcePdf_pos
    (trial_width ht hv 1 (right_mem_Icc.mpr zero_le_one)) (actual_split θ v)
    (V:=direction θ v T) (M:=commonBound θ v L) (N:=commonBound θ v L)
    (by rw [actual_profile];exact h) (by rw [actual_profile];exact h')
    0.04 (W:=actualW θ v T) (Real.sqrt_nonneg _) (Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)))
  rw [actual_profile] at he
  rw [←cost_formula ht hv hm ha]
  exact he

end Wits.Gaussian.V13.FixedPath
