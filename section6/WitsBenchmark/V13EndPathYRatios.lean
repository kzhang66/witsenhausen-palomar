/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathYTight

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}


theorem density_perturbation {c y : ℝ} (hc : |c| ≤ 49.4) (hy : |y-c| ≤ 0.00200011) :
    0.9959*sourcePdf c ≤ sourcePdf y ∧ sourcePdf y ≤ 1.0041*sourcePdf c := by
  have hd := exponent_motion hc hy
  let d := -(y^2/50)- -(c^2/50)
  have he : sourcePdf y = Real.exp d * sourcePdf c := by
    unfold d sourcePdf sourceShape
    rw [Real.exp_sub]
    field_simp
  have h₁ : 0.9959 ≤ Real.exp d := by
    unfold d
    linarith only [(abs_le.mp hd).1,Real.add_one_le_exp (-(y^2/50)- -(c^2/50))]
  have h₂ : Real.exp d ≤ 1.0041 := by
    refine (Real.exp_le_exp.mpr (abs_le.mp hd).2).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (sourcePdf_pos _).le,
    mul_le_mul_of_nonneg_right h₂ (sourcePdf_pos _).le⟩

theorem lam_moved (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002) (k : Fin 11) :
    0.9958*lam k^2 ≤ sourcePdf (displaced θ v (freeIndex k)) ∧
    sourcePdf (displaced θ v (freeIndex k)) ≤ 1.0042*lam k^2 := by
  obtain ⟨ha,hb⟩ := density_perturbation (cut_radius _) (cut_displacement ht hv (freeIndex k))
  obtain ⟨hc,hd⟩ := lam_center k
  constructor <;> linarith only [ha,hb,hc,hd,sq_nonneg (lam k)]

end Wits.Gaussian.V13.FixedPath
