/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABStrip
public import WitsBenchmark.V13EndPathYEntry

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}
variable {j : Fin 48}
def moveX (θ : ℝ) (v : Fin 14 → ℝ) (i : Fin 13) (j : Fin 48) :=
  pointW (displaced θ v) i (ruleNode j)
def moveU (θ : ℝ) (v : Fin 14 → ℝ) (p : Fin 13 × Fin 48) :=
  raised θ v p.1 (moveX θ v p.1 p.2)
def moveM (θ : ℝ) (v : Fin 14 → ℝ) (p : Fin 13 × Fin 48) :=
  ruleCoeff p.2*sourceW (displaced θ v) p.1 (ruleNode p.2)

theorem interior_rule (j : Fin 48) : |ruleNode j| ≤ 0.999 := by
  have h : ∀ k : Fin 48, 1000*|rootW k| ≤ 999*(meshScale:ℤ) := by decide +kernel
  have hh : 1000*|(rootW j:ℝ)| ≤ 999*(meshScale:ℝ) := by exact_mod_cast h j
  rw [ruleNode,abs_div,abs_of_pos ruleScale_pos,div_le_iff₀ ruleScale_pos]
  linarith only [hh]

theorem node_drift (θ : ℝ) (hv : ∀ j, |v j| ≤ 0.002) (i : Fin 13) (j : Fin 48) :
    |moveX θ v i j-nodePoint θ i j| ≤ 0.002 := by
  rw [moveX,nodePoint,point_combo,point_combo,displaced,displaced]
  convert combo_abs (nodes_checked j).2.le (hv i.succ) (hv i.castSucc) using 2
  ring

theorem still_inside (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (j : Fin 48) : moveX θ v i j ∈ phaseCell θ i := by
  obtain ⟨hl,hu⟩ := abs_le.mp (interior_rule j)
  have he := point_identity θ i (ruleNode j)
  have h' := abs_le.mp (node_drift θ hv i j)
  unfold nodePoint at h'
  have hp := width_pos ht i
  have hw := (lengths ht i).1
  exact ⟨by linarith only [he.1,h'.1,hw,mul_le_mul_of_nonneg_left hl hp.le],
    by linarith only [he.2,h'.2,hw,mul_le_mul_of_nonneg_left hu hp.le]⟩

theorem moved_limits (ht : |θ-pinned| ≤ 0.000000035) (hv : ∀ j, |v j| ≤ 0.002)
    (i : Fin 13) (j : Fin 48) :
    |moveX θ v i j| ≤ 50 ∧ |moveU θ v (i,j)| ≤ 45 ∧
    |moveU θ v (i,j)-moveX θ v i j| < 4.553 := by
  have hx := still_inside ht hv i j
  have hh := original_geometry ht hx
  refine ⟨(cell_radius ht hx).le,?_,?_⟩
  · exact (abs_add_le _ _).trans ((add_le_add hh.2.1.1.le (lift_size hv i)).trans (by norm_num))
  change |realSignal θ i (moveX θ v i j)+lifted v i-moveX θ v i j| < 4.553
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add hh.2.2.1.le (lift_size hv i)).trans_lt (by norm_num))

end Wits.Gaussian.V13.FixedPath
