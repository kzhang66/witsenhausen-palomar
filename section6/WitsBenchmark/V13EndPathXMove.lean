/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathXPhysical

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {n m k : ℕ} {x t : ℝ} {a : ℕ → ℝ}

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

theorem moved_area_bound (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002)
    (i : Fin 13) : fixedArea θ v i ≤ wideW (weightedField θ i) := by
  have h := proper_interval ht hv i
  let p := displaced θ v i.castSucc
  let q := displaced θ v i.succ
  have hp : -1.00061 ≤ localZ θ i p := (abs_le.mp
    (extension_size ht hv (left_mem_Icc.mpr h.le))).1
  have hq : localZ θ i q ≤ 1.00061 := (abs_le.mp
    (extension_size ht hv (right_mem_Icc.mpr h.le))).2
  have hpq : localZ θ i p ≤ localZ θ i q := by
    unfold localZ
    gcongr
    · exact (width_pos ht _).le
  have he := nominal_area ht (localZ θ i p) (localZ θ i q) i
  rw [cell_back ht,cell_back ht] at he
  change (∫ x in p..q, fixedRow θ i x^2*sourcePdf x) ≤ _
  rw [←he]
  exact intervalIntegral.integral_mono_interval hp hpq hq
    (Filter.Eventually.of_forall (fun x => sq_nonneg _))
    (((weighted_cont ht i).pow 2).intervalIntegrable _ _)

theorem original_area (ht : |θ-pinned| ≤ 0.000000035) :
    (∑ i, fixedArea θ 0 i) = exactBody true θ := by
  rw [←inner_total ht]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : pointW (phaseCut θ) i (-1) = phaseCut θ i.castSucc := by
    unfold pointW spanW;ring
  have hq : pointW (phaseCut θ) i 1 = phaseCut θ i.succ := by
    unfold pointW spanW;ring
  rw [innerW,nominal_area ht,hp,hq]
  simp only [fixedArea,displaced,Pi.zero_apply,add_zero]

theorem all_moved (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ i, |v i| ≤ 0.002) :
    (∑ i, fixedArea θ v i) ≤ 6.03*exactBody true θ + 13*(8/10^36) :=
  (Finset.sum_le_sum (fun i _ => moved_area_bound ht hv i)).trans (extended_total ht)

end Wits.Gaussian.V13.FixedPath
