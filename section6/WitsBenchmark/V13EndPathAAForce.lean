/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathAAJump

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

def body430 (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  g430 θ i j * weight430 θ i j * sf430 (nodeEll θ i j)
def seam430 (θ : ℝ) (k : Fin 12) :=
  jump430 θ k * source430 (seam θ k) * sf430 (cutSpeed θ k)
def force430 (θ : ℝ) :=
  (2*(∑ i, ∑ j, body430 θ i j)+(∑ k, seam430 θ k))/(d430:ℤ)^2
def reducedBody (θ : ℝ) (i : Fin 13) (j : Fin 48) :=
  2*(val430 (g430 θ i j)*val430 (weight430 θ i j)*val430 (sf430 (nodeEll θ i j)))
def reducedSeam (θ : ℝ) (k : Fin 12) :=
  val430 (jump430 θ k)*val430 (source430 (seam θ k))*val430 (sf430 (cutSpeed θ k))
def reducedForce (θ : ℝ) := (∑ i, ∑ j, reducedBody θ i j)+(∑ k, reducedSeam θ k)

theorem force_exact (θ : ℝ) : force430 θ = sf430 (reducedForce θ) := by
  have hp := d430_pos
  rw [force430,←floor_divided (by norm_num [d430] : (0:ℤ)<(d430:ℤ)^2),sf430,
    reducedForce,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_pow,Int.cast_natCast]
  congr 1
  simp only [Int.cast_sum,Finset.mul_sum,add_div,Finset.sum_div,add_mul,Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [reducedBody,body430,Int.cast_mul,Int.cast_mul]
    unfold val430
    field_simp
    skip
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [reducedSeam,seam430,Int.cast_mul,Int.cast_mul]
  unfold val430
  field_simp

theorem weighted_product {g w l : ℝ} {m : ℤ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : |l| ≤ 4)
    (hg : |g| ≤ 20000) (ha : |a-g| ≤ 1/10^24)
    (hm : |val430 m-w| ≤ 10261*eps430) :
    |a*val430 m*val430 (sf430 l)-g*w*l| ≤ 10^10*eps430+w*(4/10^24) := by
  have ha' : |a| ≤ 20001 := by linarith only [abs_sub_abs_le_abs_sub a g,ha,hg]
  have hm' : |val430 m| ≤ 2 := by
    have hh := abs_sub_abs_le_abs_sub (val430 m) w
    rw [abs_of_nonneg hw] at hh
    linarith only [hh,hm,hw',eps430_tiny]
  have h1 : |a*val430 m*val430 (sf430 l)-a*val430 m*l| ≤ 20001*2*eps430 := by
    rw [←mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha' hm' (abs_nonneg _) (by norm_num)) (phase_width _)
      (abs_nonneg _) (by norm_num)
  have h2 : |a*val430 m*l-a*w*l| ≤ 20001*(10261*eps430)*4 := by
    rw [←sub_mul,←mul_sub,abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul ha' hm (abs_nonneg _) (by norm_num)) hl
      (abs_nonneg _) (by have := eps430_pos;positivity)
  have h3 : |a*w*l-g*w*l| ≤ w*(4/10^24) := by
    rw [←sub_mul,←sub_mul,abs_mul,abs_mul,abs_of_nonneg hw]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right ha hw) hl
      (abs_nonneg _) (by positivity)).trans (by exact le_of_eq (by ring))
  refine (abs_sub_le _ (a*val430 m*l) _).trans ((add_le_add h1 ((abs_sub_le _ (a*w*l) _).trans
    (add_le_add h2 h3))).trans ?_)
  linarith only [eps430_pos]

end Wits.Gaussian.V13.FixedPath
