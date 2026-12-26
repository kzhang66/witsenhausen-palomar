/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathACIdentity

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {x y z r t a b u : ℝ} {τ c Z L X U : ℂ} {j : Fin 48}
open Complex (I)

theorem body_cut_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (hx : |x| ≤ 1) :
    |sourceTest false (fitted0 θ) θ i x-body60 θ i x| ≤ 3/10^42 := by
  have hr : |θ-pinned| ≤ 0.004 := ht.trans (by norm_num)
  have hp := phase_source_bound (disk_real hr) hx i
  rw [real_phase_source,Complex.norm_real,Real.norm_eq_abs] at hp
  have hb := (Complex.abs_re_le_norm _).trans (phase_ell_bound (disk_real hr) hx i).le
  have hu := (original_geometry ht (phase_point ht i hx)).2.1.1
  rw [from_cell ht] at hu
  have hg : |rowG (fitted0 θ) θ i x-shortRow true (fitted0 θ)
      (pointW (phaseCut θ) i x) (cellSeries θ i x)| ≤ 1/10^42 :=
    (real_trunc (measurable_fit θ) (fitted_range ht) (hu.le.trans (by norm_num)) true _).le
  simp only [sourceTest,body60,Bool.false_eq_true,if_false,←mul_sub,←sub_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul hp (mul_le_mul (mul_le_mul_of_nonneg_left hg (by norm_num))
    hb (abs_nonneg _) (by positivity)) (by positivity) (by norm_num)).trans (by norm_num)

theorem cell_cut_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) :
    |referenceW (sourceTest false (fitted0 θ) θ i)-referenceW (body60 θ i)| ≤ 6/10^42 := by
  have hi := disk_integrable (source_disk_test ht (measurable_fit θ) (fitted_range ht) false i)
  have hj := (body60_cont (ht.trans (by norm_num)) i).intervalIntegrable (μ:=volume) (-1) 1
  rw [referenceW,referenceW,←intervalIntegral.integral_sub hi hj,←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=3/10^42) ?_).trans (by norm_num)
  intro x hx
  rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
  rw [Real.norm_eq_abs]
  exact body_cut_error ht i (abs_le.mpr ⟨hx.1.le,hx.2⟩)

theorem truncForce_error (ht : |θ-pinned| ≤ 0.000000035) :
    |force0 θ-truncForce θ| ≤ 9/10^41 := by
  simp only [force0,exactBody,totalCostTerm,seamSet,Bool.false_eq_true,if_false,
    truncForce_identity (ht.trans (by norm_num)),add_sub_add_comm,←Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  refine (add_le_add (Finset.sum_le_sum fun i _ => cell_cut_error ht i)
    (Finset.sum_le_sum fun k _ => seam_cut_error ht k)).trans ?_
  norm_num

end Wits.Gaussian.V13.FixedPath
