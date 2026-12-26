/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14OuterSegment

@[expose] public section

/-! ### V14OuterHalfAxis -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13

theorem first_piece :
    -exponential 0.8/3.10 + exponential 0/3.10 ≤ ∫ x in (0:ℝ)..0.8, negativeB x := by
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ) ≤ 0.8)
    (f:=fun x => (0*x+ -1)*exponential x)
    (Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _)
    neg_integrable.1
  rw [integrated_line] at hh
  have hl (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 0.8) :
      (0*x+ -1)*exponential x ≤ negativeB x := by
    unfold negativeB
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [testB,if_pos hx.2]
    exact le_min (by linarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1-x/5.39))]) (by linarith)
  exact le_trans (le_of_eq (by ring)) (hh hl)

theorem second_piece :
    (1.2*1.17+ -1.404-1.2/3.10)*exponential 1.17/3.10 -
    (1.2*0.8+ -1.404-1.2/3.10)*exponential 0.8/3.10 ≤
      ∫ x in (0.8:ℝ)..1.17, negativeB x := by
  rw [←integrated_line (d:=1.2) (b:=-1.404) (l:=0.8) (r:=1.17)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    (Continuous.intervalIntegrable (by unfold exponential;fun_prop) _ _) neg_integrable.2.1 ?_
  intro x hx
  rw [negativeB,testB,if_neg (not_lt.mpr hx.1.le)]
  exact mul_le_mul_of_nonneg_right (le_min (by linarith [left_line hx.1.le hx.2.le])
    (by linarith [hx.2])) (Real.exp_pos _).le

theorem third_piece : 0 ≤ ∫ x in (1.17:ℝ)..1.4, negativeB x := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x hx
  have he := sep_increase (by norm_num) hx.1 (by linarith [hx.2])
  rw [negativeB,testB,if_neg (by linarith [hx.1])]
  exact mul_nonneg (le_min ((show 0 ≤ sep 1.17 by norm_num [sep,plane]).trans he)
    le_rfl) (Real.exp_pos _).le

theorem last_piece : 0.0975 ≤ ∫ x in (1.4:ℝ)..1.65, testB x := by
  let F := fun x : ℝ => 0.265+(x-1.4)
  have hc : Continuous F := by unfold F;fun_prop
  have hd (x : ℝ) : HasDerivAt (fun y => 0.265*y+(y-1.4)^2/2) (F x) x := by
    convert ((hasDerivAt_id' x).const_mul 0.265).add
      ((((hasDerivAt_id' x).sub_const 1.4).pow 2).div_const 2) using 1
    unfold F;ring
  have hi := hc.intervalIntegrable (μ:=volume) 1.4 1.65
  refine le_trans ?_ (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hi
    neg_integrable.2.2.2 (fun x hx => ?_))
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    norm_num
  · rw [testB,if_neg (by linarith [hx.1])]
    exact right_line hx.1.le hx.2.le

end Wits.Gaussian.V14.Outer
end
end

/-! ### V14OuterNarrowRadial -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Narrow
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

def sameP (x : ℝ) := (x^2-0.21^2)^2-3*0.21^2-x^2
def threshold (x : ℝ) := if x ≤ 1.4 then (0.06:ℝ) else
  if x ≤ 1.65 then (0.35:ℝ) else
  if x ≤ 1.70 then (0.5:ℝ) else
  if x ≤ 1.75 then (0.72:ℝ) else
  if x ≤ 1.80 then (1.06:ℝ) else
  if x ≤ 1.85 then (1.56:ℝ) else
  if x ≤ 1.90 then (2.29:ℝ) else
  if x ≤ 1.95 then (3.38:ℝ) else
  if x ≤ 2.00 then (4.98:ℝ) else
  if x ≤ 2.10 then (10.82:ℝ) else
  if x ≤ 2.20 then (23.53:ℝ) else 51.16
def testM (m x : ℝ) := Real.exp (-x^2/2) *
  (min (sameP x) 0 + max (sameP x) 0 * Real.exp (-0.42^2*x^2/8)/(1+m))
def sameTest (x : ℝ) := testM (threshold x) x

def iTerm (k j : ℕ) (l r : ℝ) :=
   (r^(2*k+j+1)-l^(2*k+j+1))/((2*k+j:ℕ) + (1:ℝ))
def polyArea (n : ℕ) (z e l r : ℝ) :=
  ∑ k ∈ Finset.range n, ((-z)^k/(k.factorial:ℝ))*
    (iTerm k 4 l r-1.0882*iTerm k 2 l r-(0.13035519+e)*iTerm k 0 l r)
def piece (z e : ℝ) (k : ℕ) (x : ℝ) :=
  ((-z)^k/(k.factorial:ℝ))*(x^(2*k+4)-1.0882*x^(2*k+2)-(0.13035519+e)*x^(2*k+0))

theorem piece_int (z e l r : ℝ) (k : ℕ) :
    (∫ x in l..r, piece z e k x) = ((-z)^k/(k.factorial:ℝ))*
      (iTerm k 4 l r-1.0882*iTerm k 2 l r-(0.13035519+e)*iTerm k 0 l r) := by
  unfold piece
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
    intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,integral_pow]
  · rfl
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem poly_identity (n : ℕ) (z e x : ℝ) :
    Discrete.polynomial n (z*x^2)*(sameP x-e) = ∑ k ∈ Finset.range n, piece z e k x := by
  rw [Discrete.polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [piece,←neg_mul,mul_pow,←pow_mul,pow_add,pow_add,pow_add]
  unfold sameP
  ring

theorem poly_eval (n : ℕ) (z e l r : ℝ) :
    (∫ x in l..r, Discrete.polynomial n (z*x^2)*(sameP x-e)) = polyArea n z e l r := by
  simp_rw [poly_identity]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => piece_int _ _ _ _ k
  · exact fun k _ => Continuous.intervalIntegrable (by unfold piece;fun_prop) _ _

theorem poly_integrable (n : ℕ) (z e l r : ℝ) :
    IntervalIntegrable (fun x => Discrete.polynomial n (z*x^2)*(sameP x-e)) volume l r := by
  simp_rw [poly_identity]
  exact Continuous.intervalIntegrable (by unfold piece;fun_prop) _ _


end Wits.Gaussian.V14.Outer.Narrow
end
end

/-! ### V14OuterWideRadial -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer.Wide
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000
open V13

def sameP (x : ℝ) := (x^2-0.26^2)^2-3*0.26^2-x^2
def threshold (x : ℝ) := if x ≤ 1.4 then (0.0271:ℝ) else
  if x ≤ 1.65 then (0.1953:ℝ) else
  if x ≤ 1.70 then (0.2901:ℝ) else
  if x ≤ 1.75 then (0.4310:ℝ) else
  if x ≤ 1.80 then (0.6404:ℝ) else
  if x ≤ 1.85 then (0.9515:ℝ) else
  if x ≤ 1.90 then (1.4137:ℝ) else
  if x ≤ 1.95 then (2.1005:ℝ) else
  if x ≤ 2.00 then (3.1210:ℝ) else
  if x ≤ 2.10 then (6.8904:ℝ) else
  if x ≤ 2.20 then (15.2124:ℝ) else 33.5859
def testM (m x : ℝ) := Real.exp (-x^2/2) *
  (min (sameP x) 0 + max (sameP x) 0 * Real.exp (-0.52^2*x^2/8)/(1+m))
def sameTest (x : ℝ) := testM (threshold x) x

def iTerm (k j : ℕ) (l r : ℝ) :=
   (r^(2*k+j+1)-l^(2*k+j+1))/((2*k+j:ℕ) + (1:ℝ))
def polyArea (n : ℕ) (z e l r : ℝ) :=
  ∑ k ∈ Finset.range n, ((-z)^k/(k.factorial:ℝ))*
    (iTerm k 4 l r-1.1352*iTerm k 2 l r-(0.19823024+e)*iTerm k 0 l r)
def piece (z e : ℝ) (k : ℕ) (x : ℝ) :=
  ((-z)^k/(k.factorial:ℝ))*(x^(2*k+4)-1.1352*x^(2*k+2)-(0.19823024+e)*x^(2*k+0))

theorem piece_int (z e l r : ℝ) (k : ℕ) :
    (∫ x in l..r, piece z e k x) = ((-z)^k/(k.factorial:ℝ))*
      (iTerm k 4 l r-1.1352*iTerm k 2 l r-(0.19823024+e)*iTerm k 0 l r) := by
  unfold piece
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub,
    intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,integral_pow]
  · rfl
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem poly_identity (n : ℕ) (z e x : ℝ) :
    Discrete.polynomial n (z*x^2)*(sameP x-e) = ∑ k ∈ Finset.range n, piece z e k x := by
  rw [Discrete.polynomial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [piece,←neg_mul,mul_pow,←pow_mul,pow_add,pow_add,pow_add]
  unfold sameP
  ring

theorem poly_eval (n : ℕ) (z e l r : ℝ) :
    (∫ x in l..r, Discrete.polynomial n (z*x^2)*(sameP x-e)) = polyArea n z e l r := by
  simp_rw [poly_identity]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun k _ => piece_int _ _ _ _ k
  · exact fun k _ => Continuous.intervalIntegrable (by unfold piece;fun_prop) _ _

theorem poly_integrable (n : ℕ) (z e l r : ℝ) :
    IntervalIntegrable (fun x => Discrete.polynomial n (z*x^2)*(sameP x-e)) volume l r := by
  simp_rw [poly_identity]
  exact Continuous.intervalIntegrable (by unfold piece;fun_prop) _ _


end Wits.Gaussian.V14.Outer.Wide
end
end
