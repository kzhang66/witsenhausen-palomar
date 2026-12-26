/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTaylor
public import WitsBenchmark.PracCubes

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem base_pos : 0 < (base:ℝ) := by norm_num [base,mesh]
theorem scale_pos : 0 < (scale:ℝ) := by norm_num [scale]
theorem mesh_pos : 0 < (mesh:ℝ) := by norm_num [mesh]
theorem twice_pos : 0 < (twice:ℝ) := by norm_num [twice,mesh]
theorem unit_pos : 0 < (unit:ℝ) := by norm_num [unit,arg,base,mesh]
theorem over_pos : 0 < (overUnit:ℝ) := by norm_num [overUnit,arg,base,mesh]

theorem round_up (m n : ℕ) (hn : 0 < (n:ℝ)) :
    (m:ℝ) ≤ (n:ℝ)*((m/n+1:ℕ):ℝ) := by
  have hn' : 0 < n := by exact_mod_cast hn
  exact_mod_cast (Nat.lt_mul_div_succ m hn').le

theorem round_down (m n : ℕ) :
    (n:ℝ)*((m/n:ℕ):ℝ) ≤ (m:ℝ) := by exact_mod_cast Nat.mul_div_le m n

theorem trim_up (m n : ℕ) :
    (m:ℝ)-(n:ℝ) ≤ ((m-n:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show m ≤ m-n+n by omega)

theorem trim_down {m n : ℕ} (hx : 0 ≤ x) (hu : (m:ℝ)-(n:ℝ) ≤ x) :
    ((m-n:ℕ):ℝ) ≤ x := by
  rcases le_total n m with h|h
  · rwa [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero];exact hx

theorem first_upper {u : ℕ} (hu : 0 < (u:ℝ)) (hv : u ≤ arg) :
    F ((u:ℝ)/base) ≤ (((over u-overUnit)*base*scale/(overUnit*u)+1:ℕ):ℝ)/scale := by
  have hb := base_pos
  have hs := scale_pos
  have ho := over_pos
  have hr := round_up ((over u-overUnit)*base*scale) (overUnit*u)
    (by rw [Nat.cast_mul];positivity)
  have ht := trim_up (over u) overUnit
  have he := F_eq ((u:ℝ)/base)
  rw [div_mul_eq_mul_div,div_eq_iff hb.ne'] at he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hr
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho hu)
  linarith only [hr,mul_le_mul_of_nonneg_right ((sub_le_sub_right (high_pow u hv) _).trans ht)
      (mul_pos hb hs).le,congrArg (fun x : ℝ => x*overUnit*scale) he]

theorem first_lower {u : ℕ} (hu : 0 < (u:ℝ)) :
    F (-((u:ℝ)/base)) ≤ (((unit-before u)*base*scale/(unit*u)+1:ℕ):ℝ)/scale := by
  have hb := base_pos
  have hs := scale_pos
  have ho := unit_pos
  have hr := round_up ((unit-before u)*base*scale) (unit*u)
    (by rw [Nat.cast_mul];positivity)
  have ht := trim_up unit (before u)
  have he := F_eq (-((u:ℝ)/base))
  rw [← neg_div,div_mul_eq_mul_div,div_eq_iff hb.ne',neg_div] at he
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hr
  rw [le_div_iff₀ hs]
  apply le_of_mul_le_mul_left _ (mul_pos ho hu)
  linarith only [hr,mul_le_mul_of_nonneg_right ((sub_le_sub_left (before_pow u) _).trans ht)
      (mul_pos hb hs).le,congrArg (fun x : ℝ => x*unit*scale) he]

end Wits.Gaussian.Local.Low.GridBound
