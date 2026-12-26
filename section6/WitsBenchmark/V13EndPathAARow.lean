/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAInteger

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

theorem effort_budget (q : Bool) (hx : |x| ≤ 50) (hu : |u| ≤ 45) :
    |val430 (effort430 q x u)-0.04*(if q then u-x else (u-x)^2)| ≤ 20*eps430 := by
  let v := val430 (sf430 u)-val430 (sf430 x)
  have hv : |v-(u-x)| ≤ 2*eps430 := by
    rw [show v-(u-x) = (val430 (sf430 u)-u)-(val430 (sf430 x)-x) by unfold v;ring]
    exact (abs_sub _ _).trans ((add_le_add (phase_width _) (phase_width _)).trans (by linarith))
  have hd : |v+(u-x)| ≤ 191 := by
    have hh := (abs_sub u x).trans (add_le_add hu hx)
    linarith only [abs_add_le v (u-x),abs_sub_abs_le_abs_sub v (u-x),hv,hh,eps430_tiny]
  rw [effort_exact]
  refine (abs_sub_le _ (0.04*(if q then v else v^2)) _).trans
    ((add_le_add (phase_width _) le_rfl).trans ?_)
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  cases q
  · simp only [Bool.false_eq_true,if_false]
    rw [show v^2-(u-x)^2=(v-(u-x))*(v+(u-x)) by ring,abs_mul]
    have hh := mul_le_mul hv hd (abs_nonneg _) (by linarith only [eps430_pos])
    linarith only [hh,eps430_pos]
  simp only [if_true]
  linarith only [hv,eps430_pos]

theorem noise_budget (ht : |θ-pinned| ≤ 0.000000035) (q : Bool) (hu : |u| ≤ 45) :
    |val430 (noise430 q θ u)-
      (∑ k ∈ retained135, rowPart q (gridFit θ) u (grid135 k))/135| ≤
      eps430+16201*(3.1/10^27)/135 := by
  rw [noise_exact]
  refine (abs_sub_le _ ((∑ k ∈ retained135, meshAtom q θ u k)/135) _).trans
    (add_le_add (phase_width _) ?_)
  rw [←sub_div,←Finset.sum_sub_distrib]
  exact mesh135_sum fun _ hk => mesh_atom_error ht q hu hk

theorem phase_add (j k : ℤ) : val430 (j+k) = val430 j+val430 k := by
  rw [val430,val430,val430,Int.cast_add,add_div]

theorem phase_sub (j k : ℤ) : val430 (j-k) = val430 j-val430 k := by
  rw [val430,val430,val430,Int.cast_sub,sub_div]

theorem row_budget (ht : |θ-pinned| ≤ 0.000000035) (q : Bool)
    (hx : |x| ≤ 50) (hu : |u| ≤ 45) :
    |val430 (row430 q θ x u)-mesh135 q θ x u| < 3.73/10^25 := by
  rw [row430,phase_add,mesh135,add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_le_add (effort_budget q hx hu)
    (noise_budget ht q hu)).trans_lt (by linarith only [eps430_tiny]))

theorem omitted_rows (ht : |θ-pinned| ≤ 0.000000035) (q : Bool) (hu : |u| ≤ 45) :
    |(∑ k ∈ retained135, if distance135 (sf430 u) k < 23*135 then 0
        else rowPart q (gridFit θ) u (grid135 k))/135| < 1/10^106 := by
  refine lt_of_le_of_lt (mesh135_sum (c:=500000*(1/10^115)) ?_) (by norm_num)
  intro k hk
  split
  · norm_num
  next hn =>
    rw [row_part_real,abs_mul,abs_of_pos (show 0 < gauss (grid135 k-u) from
      mul_pos norm_pos (Real.exp_pos _))]
    exact mul_le_mul (rowAtom_bound q ((abs_sub _ _).trans ((add_le_add hu
      (grid_fit_range ht _)).trans (by norm_num))) ((abs_sub _ _).trans
      ((add_le_add (mesh135_range hk) hu).trans (by norm_num))))
      (removed_gaussian hn).le (mul_pos norm_pos (Real.exp_pos _)).le (by norm_num)

end Wits.Gaussian.V13.FixedPath
