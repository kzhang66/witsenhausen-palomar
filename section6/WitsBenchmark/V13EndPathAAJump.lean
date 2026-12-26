/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAARow
public import WitsBenchmark.V13EndPathWCostCheck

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

def g430 (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  row430 true θ (nodePoint θ i j) (nodeSignal θ i j)
def jump430 (θ : ℝ) (k : Fin 12) :=
  row430 false θ (seam θ k) (realSignal θ k.castSucc (seam θ k))-
  row430 false θ (seam θ k) (realSignal θ k.succ (seam θ k))
def meshJump (θ : ℝ) (k : Fin 12) :=
  mesh135 false θ (seam θ k) (realSignal θ k.castSucc (seam θ k))-
  mesh135 false θ (seam θ k) (realSignal θ k.succ (seam θ k))
def Observed135 (θ : ℝ) : Prop :=
  ∀ (q : Bool) (x u : ℝ), |x| ≤ 50 → |u| ≤ 45 →
    |mesh135 q θ x u-shortRow q (gridFit θ) x u| ≤ 1/10^25

theorem g430_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)| < 3.73/10^25 :=
  row_budget ht _ (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
    (grid_amplitude ht i j).le

theorem at_seam430 (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    |x| ≤ 50 ∧ |realSignal θ i x| ≤ 45 :=
  ⟨(cell_radius ht (near_node ht i he).1).le,
    (original_geometry ht (near_node ht i he).1).2.1.1.le.trans (by norm_num)⟩

theorem jump430_error (ht : |θ-pinned| ≤ 0.000000035) (k : Fin 12) :
    |val430 (jump430 θ k)-meshJump θ k| < 7.46/10^25 := by
  have hl := at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  rw [jump430,phase_sub,meshJump,sub_sub_sub_comm]
  exact (abs_sub _ _).trans_lt ((add_lt_add (row_budget ht false hl.1 hl.2)
    (row_budget ht false hr.1 hr.2)).trans_le (by norm_num))

theorem g430_short (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ)
    (i : Fin 13) (j : Fin 48) :
    |val430 (g430 θ i j)-meshG θ i j| ≤ 5/10^25 := by
  have hx : |nodePoint θ i j| ≤ 50 := (cell_radius ht (phase_point ht i (nodes_checked j).2.le)).le
  exact (abs_sub_le _ (mesh135 true θ (nodePoint θ i j) (nodeSignal θ i j)) _).trans
    ((add_le_add (g430_error ht i j).le (ho true _ _ hx (grid_amplitude ht i j).le)).trans
      (by norm_num))

theorem jump430_short (ht : |θ-pinned| ≤ 0.000000035) (ho : Observed135 θ) (k : Fin 12) :
    |val430 (jump430 θ k)-costJump true θ k| < 1/10^24 := by
  have hl := at_seam430 ht k.castSucc (x:=seam θ k) (Or.inr rfl)
  have hr := at_seam430 ht k.succ (x:=seam θ k) (Or.inl rfl)
  refine (abs_sub_le _ (meshJump θ k) _).trans_lt ((add_le_add (jump430_error ht k).le le_rfl).trans_lt ?_)
  rw [costJump,meshJump,costEnd,costEnd,if_pos rfl,if_pos rfl,sub_sub_sub_comm]
  have h := (abs_sub _ _).trans (add_le_add (ho false _ _ hl.1 hl.2) (ho false _ _ hr.1 hr.2))
  linarith only [h]

end Wits.Gaussian.V13.FixedPath
