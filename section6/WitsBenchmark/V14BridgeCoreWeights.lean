/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreInterior
public import WitsBenchmark.V13EndPathXLink
public import WitsBenchmark.V14BridgeRefinedSwitch

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference (classical)
open V13 V13.FixedPath V13.Flow ClassicalBounds Central
set_option maxHeartbeats 8500000
set_option maxRecDepth 18000
variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13} {T : ℝ → ℝ}

theorem same_pin : Arc.pinned = pinned := rfl
theorem same_columns : Arc.arcColumns = arcColumns := rfl
theorem same_rows : Arc.liftRows = liftRows := rfl
theorem same_series : Arc.arcSeries = arcSeries := by
  have hh : Arc.cheb = cheb := by
    funext n y
    induction n using Nat.twoStepInduction with
    | zero => simp [Arc.cheb,cheb]
    | one => simp [Arc.cheb,cheb]
    | more n h1 h2 => rw [Arc.cheb,cheb,h1,h2]
  funext r t
  rw [Arc.arcSeries,arcSeries,hh];rfl

theorem same_cut : Arc.phaseCut = phaseCut := by
  funext t k
  rw [Arc.phaseCut,phaseCut,same_series,same_columns];rfl

theorem same_displaced : Arc.displaced = displaced := by
  funext t w k
  rw [Arc.displaced,displaced,same_cut]

theorem same_profile : Arc.raised = raised := by
  have hs : Arc.cheb = cheb := by
    funext n y
    induction n using Nat.twoStepInduction with
    | zero => simp [Arc.cheb,cheb]
    | one => simp [Arc.cheb,cheb]
    | more n h1 h2 => rw [Arc.cheb,cheb,h1,h2]
  funext t w k x
  simp only [Arc.raised,raised,Arc.lifted,lifted,same_rows,Arc.realSignal,realSignal,
    Arc.cellSeries,cellSeries,Arc.coeffRow,coeffRow,Arc.localZ,localZ,Arc.phaseLength,
    phaseLength,same_columns,same_cut,same_series,hs]
  rfl

theorem Box.interior_eq (b : Box θ v) : Arc.interior v = v := by
  funext j
  rw [Arc.interior]
  split
  next h => rcases h with rfl|rfl;exact b.first.symm;exact b.last.symm
  rfl

theorem density_same (x : ℝ) : sourcePdf x = dens classical x := by
  rw [density_identity,show classical.σ = 5 by rfl,sourcePdf,sourceShape,unitFactor,
    mul_inv_rev,div_eq_mul_inv,neg_div]
  norm_num
  ring

theorem slots : Function.Bijective Arc.slot := by
  let l : Fin 12 → Fin 12 := ![11,10,9,8,7,6,0,1,2,3,4,5]
  have h : Function.LeftInverse l Arc.slot := by intro i;fin_cases i <;> apply Fin.ext <;> rfl
  have g : Function.Surjective Arc.slot := Finite.surjective_of_injective h.injective
  exact ⟨h.injective,g⟩

theorem v_agree (θ : ℝ) (v : Fin 14 → ℝ) : Arc.Vcost θ v = actualV θ v := by
  unfold Arc.Vcost actualV velSq
  congr 1
  apply Finset.sum_bijective Arc.slot slots (fun _ => by simp)
  intro k _
  simp only [Arc.rank,same_cut,switchWeight,Flow.left,Flow.cut,trialCells,
    zero_mul,add_zero,density_same]

end Wits.Gaussian.V14.Inward.Reach
