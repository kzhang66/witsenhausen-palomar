/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAMesh
public import WitsBenchmark.V13EndPathAACoverage_M

@[expose] public section

set_option exponentiation.threshold 2000

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Reference.Rule (angle angle_deriv diff_estimate angle_zero four_angles floor_divided)
variable {x a b r t u y z : ℝ}

theorem phase_exp_lip (ha : a ≤ 0) (hb : b ≤ 0) :
    |Real.exp a-Real.exp b| ≤ |a-b| := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact Reference.Rule.exp_move h ha
  rw [abs_sub_comm,abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
  exact Reference.Rule.exp_move h hb

theorem gauss_width (hy : |y| ≤ 60) (hu : |u| ≤ 45) :
    |gauss (y-val430 (sf430 u))-gauss (y-u)| ≤ 106*eps430 := by
  let v := val430 (sf430 u)
  have hv : |v| ≤ 46 := by
    have h := (abs_sub_abs_le_abs_sub v u).trans (phase_width u)
    linarith only [h,hu,eps430_tiny]
  have he : |y-v+(y-u)| ≤ 211 := (abs_add_le _ _).trans
    ((add_le_add ((abs_sub _ _).trans (add_le_add hy hv))
      ((abs_sub _ _).trans (add_le_add hy hu))).trans (by norm_num))
  have hd : |-( (y-v)^2/2)- -( (y-u)^2/2)| ≤ 106*eps430 := by
    rw [show -((y-v)^2/2)- -((y-u)^2/2) = (v-u)*(y-v+(y-u))/2 by ring,abs_div,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h := mul_le_mul (show |v-u| ≤ eps430 from phase_width _) he (abs_nonneg _) eps430_pos.le
    linarith only [h,eps430_pos]
  rw [gauss,gauss,←mul_sub,abs_mul,abs_of_pos norm_pos]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [normal_hull.2])).trans ?_
  exact (phase_exp_lip (by nlinarith) (by nlinarith)).trans hd

theorem kept_gaussian {k : ℤ} (hk : |grid135 k| ≤ 60) (hu : |u| ≤ 45)
    (hn : distance135 (sf430 u) k < 23*135) :
    |val430 (mesh430 (sf430 u) k)-gauss (grid135 k-u)| < 10^14*eps430 := by
  obtain ⟨ha,he⟩ := phase_indices (sf430 u) k
  have hg := ray_budget ha hn.le
  rw [←he,gauss,sq_abs,←gauss] at hg
  rw [mesh430,if_pos hn]
  refine (abs_sub_le _ (gauss (grid135 k-val430 (sf430 u))) _).trans_lt ?_
  exact (add_le_add hg (gauss_width hk hu)).trans_lt (by linarith only [eps430_pos])

theorem removed_gaussian {k : ℤ} (hn : ¬distance135 (sf430 u) k < 23*135) :
    gauss (grid135 k-u) < 1/10^115 := by
  obtain ⟨ha,he⟩ := phase_indices (sf430 u) k
  have hn' : (23:ℝ)*135 ≤ distance135 (sf430 u) k := by exact_mod_cast le_of_not_gt hn
  have hh := abs_sub_le (grid135 k) u (val430 (sf430 u))
  rw [abs_sub_comm u] at hh
  exact phase_omitted (by linarith only [he,hn',ha.1,hh,phase_width u])

theorem kernel430_unit (u k : ℤ) : val430 (mesh430 u k) ∈ Icc (0:ℝ) 1 := by
  rw [mesh430]
  split
  · exact (ray_error (phase_indices u k).1 _).1
  norm_num [val430]

end Wits.Gaussian.V13.FixedPath
