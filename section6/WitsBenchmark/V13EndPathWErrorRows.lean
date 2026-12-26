/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWRefitRows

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


theorem combined_error {A m : ℝ}
    (ht : |θ-pinned| ≤ 0.000000035) (hu : |u| ≤ 45)
    (hm : 0 < m) (hm' : m ≤ 1) (force : Bool) (x : ℝ)
    (he : ∀ y : ℝ, |y| ≤ 60 → m*|factorGap force θ u y| ≤ A) :
    m*|row0 force (fitted0 θ) x u-shortRow force (gridFit θ) x u| ≤ 1/10^42+A*120 := by
  have ha := real_trunc (measurable_fit θ) (fitted_range ht) hu force x
  have hi := (row_integrable (measurable_fit θ) (fitted_range ht) hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  have hj := (row_integrable (measurable_grid θ) (grid_fit_range ht) hu force).intervalIntegrable
    (a:=(-60:ℝ)) (b:=60)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (shortRow force (fitted0 θ) x u) _)
    hm.le).trans ?_
  rw [mul_add]
  refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hm').trans ha.le) ?_
  rw [shortRow,shortRow,add_sub_add_left_eq_sub,←intervalIntegral.integral_sub hi hj,
    ←abs_of_pos hm,←abs_mul,←intervalIntegral.integral_const_mul,←Real.norm_eq_abs,
    show (120:ℝ) = |(60:ℝ)- -60| by norm_num]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro y hy
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hm]
  exact he y (abs_le.mpr (by
    rw [uIoc_of_le (by norm_num : (-60:ℝ)≤60)] at hy
    exact ⟨hy.1.le,hy.2⟩))

def fullG (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  row0 true (fitted0 θ) (nodePoint θ i j) (nodeSignal θ i j)
def meshG (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  shortRow true (gridFit θ) (nodePoint θ i j) (nodeSignal θ i j)

theorem grid_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13) (j : Fin 48) :
    nodeWeight θ i j*|fullG θ i j-meshG θ i j| ≤ 73/10^42 := by
  exact (combined_error ht (grid_amplitude ht i j).le (small_weight ht i j).1
    (small_weight ht i j).2 true _ (fun _ => node_gap ht i j)).trans (by norm_num)

theorem cut_row_error (ht : |θ-pinned| ≤ 0.000000035) (i : Fin 13)
    (he : x = phaseCut θ i.castSucc ∨ x = phaseCut θ i.succ) :
    sourcePdf x*|row0 false (fitted0 θ) x (realSignal θ i x)-
      shortRow false (gridFit θ) x (realSignal θ i x)| ≤ 288/10^42 := by
  have hu : |realSignal θ i x| ≤ 45 :=
    (original_geometry ht (near_node ht i he).1).2.1.1.le.trans (by norm_num)
  exact (combined_error ht hu (sourcePdf_pos x) ((source_upper x).trans (by norm_num))
    false x (fun _ => cut_gap ht i he)).trans (by norm_num)

end Wits.Gaussian.V13.FixedPath
