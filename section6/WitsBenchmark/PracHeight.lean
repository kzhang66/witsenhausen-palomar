/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFloor
public import Wits.BoxRounding

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

theorem unit_upper : unitFactor ≤ 0.39895 := by
  have h := TableBound.normal_box.2
  norm_num [TableBound.prec,TableBound.cHigh] at h
  linarith

theorem density_poly (m u : ℕ) (hm : 0 < (m:ℝ)) :
    0.39895*exp (-((32:ℕ)*((u:ℝ)/m))) ≤
      ((39895*scale*(6*m^3)^32/(100000*(cubed m u)^32)+1:ℕ):ℝ)/scale := by
  have hs := scale_pos
  have hp : 0 < (cubed m u:ℝ) := by
    unfold cubed cubeNum cubeOdd
    push_cast;positivity
  have hr := round_up (39895*scale*(6*m^3)^32) (100000*(cubed m u)^32)
    (by rw [Nat.cast_mul,Nat.cast_pow];positivity)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hr
  rw [Real.exp_neg,Real.exp_nat_mul]
  have hj := pow_le_pow_left₀ (by positivity) (cubed_lower m u hm) 32
  refine le_trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hj) (by norm_num)) ?_
  rw [div_pow,inv_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) hs]
  linarith only [hr]

theorem height_upper {j : ℕ} (hz : (j:ℝ)/mesh ≤ |z|) :
    TableBound.bell z ≤ (height j:ℝ)/scale := by
  have he := density_poly (32*base) (j^2) (by norm_num [base,mesh])
  refine le_trans ?_ he
  rw [TableBound.bell_eq,Quad.shape]
  refine mul_le_mul unit_upper (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by norm_num)
  have hj := pow_le_pow_left₀ (by positivity) hz 2
  rw [sq_abs] at hj
  norm_num [base,mesh] at hj ⊢
  linarith

end Wits.Gaussian.Local.Low.GridBound
