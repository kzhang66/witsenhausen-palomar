/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndPathAAPairGap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

def retained135 : Finset ℤ := Finset.Icc (-8100:ℤ) 8100
def meshAtom (q : Bool) (θ u : ℝ) (k : ℤ) :=
  rowAtom q (val430 (sf430 u)-val430 (fit430 θ k)) (grid135 k-val430 (sf430 u)) *
    val430 (mesh430 (sf430 u) k)
def mesh135 (q : Bool) (θ x u : ℝ) :=
  0.04*(if q then u-x else (u-x)^2)+
    (∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135

theorem mesh135_size : retained135.card = 16201 := by
  rw [retained135,Int.card_Icc];rfl

theorem mesh135_range {k : ℤ} (hk : k ∈ retained135) : |grid135 k| ≤ 60 := by
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hk
  have h₁ : (-8100:ℝ) ≤ k := by exact_mod_cast hl
  have h₂ : (k:ℝ) ≤ 8100 := by exact_mod_cast hr
  rw [grid135,abs_le]
  constructor <;> linarith

theorem mesh135_sum {f : ℤ → ℝ} {c : ℝ} (hf : ∀ k ∈ retained135, |f k| ≤ c) :
    |(∑ k ∈ retained135, f k)/135| ≤ 16201*c/135 := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<135)]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum hf).trans ?_)) (by norm_num)
  rw [Finset.sum_const,mesh135_size,nsmul_eq_mul]
  norm_num

theorem row_part_real (q : Bool) (θ u y : ℝ) : rowPart q (gridFit θ) u y =
    rowAtom q (u-gridFit θ y) (y-u)*gauss (y-u) := by
  cases q <;> rfl

theorem mesh_atom_error (ht : |θ-pinned| ≤ 0.000000035) (q : Bool)
    (hu : |u| ≤ 45) {k : ℤ} (hk : k ∈ retained135) :
    |meshAtom q θ u k-rowPart q (gridFit θ) u (grid135 k)| ≤ 3.1/10^27 := by
  have hy := mesh135_range hk
  have he : |u-gridFit θ (grid135 k)| ≤ 90 := (abs_sub _ _).trans
    ((add_le_add hu (grid_fit_range ht _)).trans (by norm_num))
  have hz : |grid135 k-u| ≤ 105 := (abs_sub _ _).trans ((add_le_add hy hu).trans (by norm_num))
  have hg : |(val430 (sf430 u)-val430 (fit430 θ k))-(u-gridFit θ (grid135 k))| ≤
      2/10^31+2*eps430 := by
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (phase_width _) (tightened_fit ht hy)).trans
      (by linarith))
  have hd : |grid135 k-val430 (sf430 u)-(grid135 k-u)| ≤ eps430 := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm];exact phase_width _
  have hh := rowAtom_gap q he hz hg hd
  rw [meshAtom,row_part_real]
  refine (abs_sub_le _
    (rowAtom q (u-gridFit θ (grid135 k)) (grid135 k-u)*val430 (mesh430 (sf430 u) k)) _).trans ?_
  rw [←sub_mul,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (kernel430_unit _ _).1]
  exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (kernel430_unit _ _).2).trans hh)
    (mul_le_mul (rowAtom_bound q he hz) (likelihood_budget hy hu) (abs_nonneg _)
    (by norm_num))).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
