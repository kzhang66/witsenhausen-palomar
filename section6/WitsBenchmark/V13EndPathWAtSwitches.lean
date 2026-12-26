/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWErrorRows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}


def seam (θ : ℝ) (k : Fin 12) := phaseCut θ k.succ.castSucc
def costEnd (short : Bool) (θ : ℝ) (i : Fin 13) (x : ℝ) :=
  if short then shortRow false (gridFit θ) x (realSignal θ i x)
  else row0 false (fitted0 θ) x (realSignal θ i x)
def costJump (short : Bool) (θ : ℝ) (k : Fin 12) :=
  costEnd short θ k.castSucc (seam θ k)-costEnd short θ k.succ (seam θ k)
def cutSpeed (θ : ℝ) (k : Fin 12) :=
  (phaseOp (indexCut k.succ.castSucc) (phaseD θ)).re

theorem seam_speed (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    HasDerivAt (fun t => seam t k) (cutSpeed θ k) θ ∧ |cutSpeed θ k| < 1.34 := by
  have hh := (phaseOp_diff (g:=phaseT) (indexCut k.succ.castSucc) (ph_first θ)).real_of_complex
  refine ⟨?_,(Complex.abs_re_le_norm _).trans_lt
    (switch_control (disk_real (ht.trans (by norm_num))) _).1⟩
  simpa only [indexCut,original_extension,Complex.ofReal_re,seam,phaseCut,cutSpeed] using hh

theorem end_value (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) (short : Bool) :
    |costEnd short θ i x| ≤ 10^4 := by
  have hx := (near_node ht i he).1
  have hu : |realSignal θ i x| ≤ 45 :=
    (original_geometry ht hx).2.1.1.le.trans (by norm_num)
  cases short
  · exact (real_row_range (fitted_range ht) hu (cell_radius ht hx).le false).trans (by norm_num)
  · exact (short_range (measurable_grid θ) (grid_fit_range ht) hu (cell_radius ht hx).le false).le

theorem delta_error (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    sourcePdf (seam θ k)*|costJump false θ k-costJump true θ k| ≤ 576/10^42 := by
  have ha := cut_row_error ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hb := cut_row_error ht k.succ (x:=seam θ k) (Or.inl rfl)
  rw [costJump,costJump,sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sourcePdf_pos _).le).trans ?_
  rw [mul_add]
  exact (add_le_add ha hb).trans (by norm_num)

theorem delta_bound (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) (short : Bool) :
    |costJump short θ k| ≤ 20000 := by
  rw [costJump]
  exact (abs_sub _ _).trans ((add_le_add
    (end_value ht k.castSucc (x:=seam θ k) (Or.inr rfl) short)
    (end_value ht k.succ (x:=seam θ k) (Or.inl rfl) short)).trans (by norm_num))

def costTerm (sq short : Bool) (θ : ℝ) (k : Fin 12) :=
  sourcePdf (seam θ k)*(if sq then (costJump short θ k)^2
    else cutSpeed θ k*costJump short θ k)

theorem cost_term_bound (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) (sq : Bool) :
    |costTerm sq false θ k-costTerm sq true θ k| ≤
      (if sq then 40000 else 1.34)*(576/10^42) := by
  rw [costTerm,costTerm,←mul_sub,abs_mul,abs_of_pos (sourcePdf_pos _)]
  cases sq
  · simp only [Bool.false_eq_true,if_false,←mul_sub,abs_mul]
    rw [mul_left_comm]
    exact mul_le_mul (seam_speed ht k).2.le (delta_error ht k)
      (mul_nonneg (sourcePdf_pos _).le (abs_nonneg _)) (by norm_num)
  · simp only [if_true,sq_sub_sq,abs_mul]
    have hh := (abs_add_le _ _).trans ((add_le_add
      (delta_bound ht k false) (delta_bound ht k true)).trans
      (by norm_num : (20000:ℝ)+20000≤40000))
    rw [mul_left_comm]
    exact mul_le_mul hh (delta_error ht k)
      (mul_nonneg (sourcePdf_pos _).le (abs_nonneg _)) (by norm_num)

end Wits.Gaussian.V13.FixedPath
