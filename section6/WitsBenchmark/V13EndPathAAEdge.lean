/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAACoverage_M
public import WitsBenchmark.V13EndPathAALikelihood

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

theorem terminal_band (ht : |θ-pinned| ≤ 0.000000035) (j : Fin 48) :
    nodeSignal θ 0 j < -44.5 ∧ 44.5 < nodeSignal θ 12 j := by
  have hh (i : Fin 13) : |nodeSignal θ i j-phaseCenter pinned i| < 0.21 := by
    have h1 : |nodeSignal θ i j-phaseCenter θ i| < 0.195 :=
      (original_geometry ht (phase_point ht i (nodes_checked j).2.le)).2.2.2.1
    have hd := center_drift ht i
    rw [←center_zero] at hd
    exact (abs_sub_le _ (phaseCenter θ i) _).trans_lt (by linarith only [hd,h1])
  exact ⟨by linarith only [(abs_lt.mp (hh 0)).2,(amplitude_start 0).2.1],
    by linarith only [(abs_lt.mp (hh 12)).1,(amplitude_start 0).2.2]⟩

theorem mesh_witness (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 60) :
    ∃ i j, |y-nodeSignal θ i j| ≤ 15.5 := by
  rcases le_or_gt |y| 44 with hc|hc
  · obtain ⟨i,j,_,hh⟩ := central_grid ht hc
    exact ⟨i,j,hh.le.trans (by norm_num)⟩
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have h := terminal_band ht 0
  rcases lt_abs.mp hc with ha|ha
  · obtain ⟨_,hv⟩ := abs_lt.mp (grid_amplitude ht 12 0)
    refine ⟨12,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hu,h.2,hv,ha]
  obtain ⟨hv,_⟩ := abs_lt.mp (grid_amplitude ht 0 0)
  refine ⟨0,0,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [hl,h.1,hv,ha]

theorem signal_contribution (ht : |θ-pinned| ≤ 0.000000035)
    {j : Fin 48} (y B : ℝ) (hb : (y-nodeSignal θ i j)^2/2 ≤ B) :
    Real.exp (-(59+B)) < singleDensity θ y i j := by
  let x := nodePoint θ i j
  have hx : |x| < 50 := cell_radius ht (phase_point ht i (nodes_checked j).2.le)
  let d := -(x^2/50)-((y-nodeSignal θ i j)^2/2)
  have hg : -(59+B) ≤ -9+d := by
    unfold d
    nlinarith only [hb,(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  have he : Real.exp (-9) < 0.00658*(unitFactor/5)*unitFactor := by
    have hh : (2.718:ℝ)^9 ≤ Real.exp 9 := by simpa using exp_lower_nat 9
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) hh).trans_lt ?_
    nlinarith only [normal_hull.1]
  have he' : Real.exp (-9) < ruleCoeff j*(phaseLength θ i/2)*(unitFactor/5)*unitFactor :=
    he.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (grid_weight ht i j).le
      (div_nonneg norm_pos.le (by norm_num))) norm_pos.le)
  refine (Real.exp_le_exp.mpr hg).trans_lt ?_
  rw [Real.exp_add]
  refine (mul_lt_mul_of_pos_right he' (Real.exp_pos _)).trans_eq ?_
  rw [singleDensity,nodeWeight,sourcePdf,sourceShape,gauss]
  unfold d x
  rw [sub_eq_add_neg (-(nodePoint θ i j ^ 2 / 50)),Real.exp_add]
  ring

theorem central_witness (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 44) :
    ∃ i j, |y-nodePoint θ i j| < 0.5 ∧ |y-nodeSignal θ i j| < 5.06 ∧
    Real.exp (-80) < singleDensity θ y i j := by
  obtain ⟨i,j,ha,hb⟩ := central_grid ht hy
  refine ⟨i,j,ha,hb,?_⟩
  rw [show (-80:ℝ) = -(59+21) by norm_num]
  exact signal_contribution ht y 21 (by nlinarith only [(abs_lt.mp hb).1,(abs_lt.mp hb).2])

theorem phase_density (ht : |θ-pinned| ≤ 0.000000035) (hy : |y| ≤ 60) :
    Real.exp (-182) < gridDensity θ y := by
  obtain ⟨i,j,h⟩ := mesh_witness ht hy
  refine lt_of_lt_of_le ?_ (retain_one ht y i j)
  rw [show (-182:ℝ) = -(59+123) by norm_num]
  exact signal_contribution ht y 123 (by nlinarith only [(abs_le.mp h).1,(abs_le.mp h).2])

end Wits.Gaussian.V13.FixedPath
