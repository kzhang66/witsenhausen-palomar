/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRemainder
public import WitsBenchmark.PracColumn
public import Wits.ResolutionMills

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Real (exp)
noncomputable section
namespace Wits.Gaussian.Local.Low.GridBound
set_option maxHeartbeats 36000000
set_option maxRecDepth 20000
variable {x y z d q w t u v a b k l c e L H : ℝ}

open TableBound

theorem outer_den (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) (hz : 6 ≤ |z|) :
    0 < penalty d q z ∧ quotient d q z ≤ 30*(1+likelihood d z) := by
  let x := z-d/2
  have hx : 5.5 ≤ |x| := by
    have h1 := abs_add_le x (d/2)
    rw [abs_of_pos (by positivity : 0 < d/2),show x+d/2=z by unfold x;ring] at h1
    linarith
  have h2 : 4*(2+|d*x|) ≤ x^2 := by
    rw [abs_mul,abs_of_pos hd]
    nlinarith [sq_abs x,mul_le_of_le_one_left (abs_nonneg x) hb,sq_nonneg (|x|-5.5)]
  have hg := mul_le_mul_of_nonneg_right h2 (G_nn (d*x))
  have hx4 : 4 ≤ x^2*G (d*x) := by linarith only [G_floor (d*x),hg]
  have he := G_eq (d*x)
  rw [mul_pow] at he
  have hm : 4*d^2 ≤ exp (d*x)-1-d*x := by
    linarith only [he,mul_le_mul_of_nonneg_left hx4 (sq_nonneg d)]
  have hv : likelihood d z = exp (d*x) := by unfold likelihood x;ring_nf
  have hw : ladder z = 1 := by unfold ladder;split_ifs <;> linarith
  have ht : exp (d*x)-1-d*x ≤ 15*penalty d q z := by
    rw [penalty,hw,hv]
    have hj : d*x=d*z-d^2/2 := by unfold x;ring
    have hu := mul_le_mul_of_nonneg_right hq (sq_nonneg d)
    linear_combination 14*hm + 15*hu + (1/2)*sq_nonneg d - 15*hj
  have hp : 0 < penalty d q z := by linarith only [hm,ht,sq_pos_of_pos hd]
  refine ⟨hp,?_⟩
  rw [quotient,div_le_iff₀ hp,hv]
  linarith only [square_both (d*x),mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1+exp (d*x) by positivity)]

theorem tail_point (hd : 0 < d) (hb : d ≤ 1) (hq : q ≤ 3.2) (hz : 6 ≤ z) :
    0 < penalty d q z ∧ 0 < penalty d q (-z) ∧
    paired d q z ≤ 30*(2*bell z+gaussianPDFReal d 1 z+gaussianPDFReal (-d) 1 z) := by
  have h1 : 6 ≤ |z| := hz.trans (le_abs_self _)
  obtain ⟨hp,hu⟩ := outer_den hd hb hq h1
  obtain ⟨hn,hv⟩ := outer_den hd hb hq (show 6 ≤ |-z| by rwa [abs_neg])
  have h0 : 0 ≤ bell z := gaussianPDFReal_nonneg ..
  have he : likelihood d (-z)=likelihood (-d) z := by unfold likelihood;ring_nf
  rw [he] at hv
  refine ⟨hp,hn,?_⟩
  rw [paired,part,part,bell_neg,← tilt_pdf,← tilt_pdf]
  linarith only [mul_le_mul_of_nonneg_right hu h0,mul_le_mul_of_nonneg_right hv h0]

theorem tail_cap5 (hy : 5 ≤ y) : TableBound.Q y ≤ 0.000002 := by
  refine le_trans (Resolution.tail_half (by linarith)) ?_
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
  have ht := Real.exp_le_exp.mpr (show (12:ℕ)*(1:ℝ)+1/2 ≤ y^2/2 by norm_num;nlinarith)
  rw [Real.exp_add,Real.exp_nat_mul] at ht
  have hu : (2.718:ℝ)^12*1.625 ≤ exp 1^12*exp (1/2) := by
    apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 12)
      _ (by norm_num) (by positivity)
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1/2) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at hh
    linarith
  linarith only [hu,ht]

theorem tail_cap6 : TableBound.Q 6 ≤ 0.00000002 := by
  refine le_trans (Resolution.tail_half (by norm_num)) ?_
  rw [Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _)]
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith [Real.exp_one_gt_d9] : (2.7:ℝ) ≤ exp 1) 18
  rw [← Real.exp_nat_mul,show (18:ℕ)*(1:ℝ) = 6^2/2 by norm_num] at ht
  linarith only [ht]

end Wits.Gaussian.Local.Low.GridBound
