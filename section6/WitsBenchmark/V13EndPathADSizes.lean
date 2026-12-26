/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathADLikelihood

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

variable {t x y z a b r u : ℝ} {k : Fin 12} {j : Fin 14}

theorem phase_sizes (ht : |θ-pinned| ≤ 0.004) (hx : |x| ≤ 1) (i : Fin 13) :
    |argX θ i x| ≤ 50 ∧ |argV θ i x| ≤ 1.34 ∧ |argL θ i| ≤ 1.34 ∧
    |cellSeries θ i x| ≤ 45 ∧ |argD θ i x| ≤ 1.39 ∧ |argE θ i x| ≤ 4 := by
  have ⟨hn,_,hu,_⟩ := phase_node_bounds (disk_real ht) hx i
  rw [diskNode_real,Complex.norm_real,Real.norm_eq_abs] at hn
  rw [profile_extension,Complex.norm_real,Real.norm_eq_abs] at hu
  have ⟨hv,hl,hd,_⟩ := phase_disk_geometry (disk_real ht) hx i
  rw [(disk_derivatives i θ x).2.2.1.deriv] at hv
  rw [(disk_derivatives i θ x).1.deriv] at hl
  rw [(signal_calculus i θ x).1.deriv] at hd
  exact ⟨hn,(Complex.abs_re_le_norm _).trans hv.le,(Complex.abs_re_le_norm _).trans hl.le,hu,
    (Complex.abs_re_le_norm _).trans hd.le,(Complex.abs_re_le_norm _).trans
      (phase_ell_bound (disk_real ht) hx i).le⟩

theorem wide_len (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) : 0 < phaseLength θ i :=
  lt_trans (by norm_num) (length_full ht i).1

theorem wide_mass (ht : |θ-pinned| ≤ 0.004) (i : Fin 13) (x : ℝ) :
    0 < argW θ i x ∧ argW θ i x ≤ 0.37 := by
  rw [argW_eq]
  exact ⟨mul_pos (half_pos (wide_len ht i)) (sourcePdf_pos _),
    (mul_le_mul (div_le_div_of_nonneg_right (length_full ht i).2.le (by norm_num))
      (source_upper _) (sourcePdf_pos _).le (by norm_num)).trans (by norm_num)⟩

theorem wide_pos (ht : |θ-pinned| ≤ 0.004) (y : ℝ) (i : Fin 13) (x : ℝ) :
    0 < rowMass θ y i x := mul_pos (wide_mass ht i x).1 (bell_positive _)

theorem wide_den (ht : |θ-pinned| ≤ 0.004) (y : ℝ) : 0 < density0 θ y := by
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  exact intervalIntegral.integral_pos (by norm_num) (mass_cont θ y i).continuousOn
    (fun x _ => (wide_pos ht y i x).le) ⟨0,by norm_num,wide_pos ht y i 0⟩

end Wits.Gaussian.V13.FixedPath
