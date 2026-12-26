/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAPerturb
public import WitsBenchmark.V13EndPathAAEdge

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

def entry430 (θ : ℝ) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  mesh430 (sf430 (nodeSignal θ i j)) k * weight430 θ i j
def column430 (θ : ℝ) (k : ℤ) (i : Fin 13) (j : Fin 48) :=
  val430 (mesh430 (sf430 (nodeSignal θ i j)) k)*val430 (weight430 θ i j)
def mass430 (θ : ℝ) (k : ℤ) := ∑ i, ∑ j, entry430 θ k i j
def mean430 (θ : ℝ) (k : ℤ) :=
  ∑ i, ∑ j, entry430 θ k i j * sf430 (nodeSignal θ i j)
def fit430 (θ : ℝ) (k : ℤ) := mean430 θ k / mass430 θ k
def approxMass (θ : ℝ) (k : ℤ) := ∑ i, ∑ j, column430 θ k i j
def approxMean (θ : ℝ) (k : ℤ) :=
  ∑ i, ∑ j, column430 θ k i j * val430 (sf430 (nodeSignal θ i j))

theorem likelihood_budget {k : ℤ} (hk : |grid135 k| ≤ 60) (hu : |u| ≤ 45) :
    |val430 (mesh430 (sf430 u) k)-gauss (grid135 k-u)| ≤ 1/10^115 := by
  by_cases hn : distance135 (sf430 u) k < 23*135
  · exact (kept_gaussian hk hu hn).le.trans (by linarith only [eps430_tiny])
  rw [mesh430,if_neg hn,val430,Int.cast_zero,zero_div,zero_sub,abs_neg]
  have hp : 0 < gauss (grid135 k-u) := mul_pos norm_pos (Real.exp_pos _)
  rw [abs_of_pos hp]
  exact (removed_gaussian hn).le

theorem omitted_density (ht : |θ-pinned| ≤ 0.000000035) (k : ℤ) :
    ∑ i, ∑ j, nodeWeight θ i j*
      (if distance135 (sf430 (nodeSignal θ i j)) k < 23*135 then 0 else
        gauss (grid135 k-nodeSignal θ i j)) < 1/10^114 := by
  refine phase_cell_tail ht (fun i j =>
    if distance135 (sf430 (nodeSignal θ i j)) k < 23*135 then 0 else
        gauss (grid135 k-nodeSignal θ i j)) ?_
  intro i j
  split
  · norm_num
  next h => exact (removed_gaussian h).le

theorem column430_error (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) :
    |column430 θ k i j-singleDensity θ (grid135 k) i j| ≤ 2/10^115 := by
  rw [singleDensity,mul_comm (nodeWeight θ i j)]
  refine (product_gap (kernel430_unit _ _) ⟨(node_positive ht i j).le,node_bounded ht i j⟩
    (val430 (weight430 θ i j)) (gauss (grid135 k-nodeSignal θ i j))).trans ?_
  exact (add_le_add (node_weight_error ht i j)
    (likelihood_budget hk (grid_amplitude ht i j).le)).trans (by linarith only [eps430_tiny])

theorem column430_range (ht : |θ-pinned| ≤ 0.000000035) {k : ℤ} (hk : |grid135 k| ≤ 60)
    (i : Fin 13) (j : Fin 48) : |column430 θ k i j| ≤ 2 := by
  have he : gauss (grid135 k-nodeSignal θ i j) ≤ 1 := by
    refine (mul_le_of_le_one_right norm_pos.le (Real.exp_le_one_iff.mpr ?_)).trans
      (by linarith only [normal_hull.2])
    nlinarith
  have hl := (mul_le_of_le_one_right (node_positive ht i j).le he).trans (node_bounded ht i j)
  have hu : singleDensity θ (grid135 k) i j ≤ 1 := hl
  obtain ⟨hl',hu'⟩ := abs_le.mp (column430_error ht hk i j)
  exact abs_le.mpr ⟨by linarith only [hl',single_pos ht (grid135 k) i j],
    by linarith only [hu,hu']⟩

end Wits.Gaussian.V13.FixedPath
