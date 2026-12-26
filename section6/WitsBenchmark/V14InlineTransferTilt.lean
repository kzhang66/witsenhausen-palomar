/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferExp
public import Wits.Bootstrap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

def A (z w : ℝ) := exp (z*w-w^2/2)
def N (z w : ℝ) := w*A z w
def N₁ (z w : ℝ) := (1+w*(z-w))*A z w
def N₂ (z w : ℝ) := (2*(z-w)+w*((z-w)^2-1))*A z w

theorem A_deriv (z w : ℝ) : HasDerivAt (A z) ((z-w)*A z w) w := by
  have h := (((hasDerivAt_id' w).const_mul z).sub (((hasDerivAt_id' w).pow 2).div_const 2)).exp
  convert h using 1
  try any_goals (funext _; rfl)
  unfold A
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  norm_num
  ring

theorem N_deriv (z w : ℝ) : HasDerivAt (N z) (N₁ z w) w := by
  convert (hasDerivAt_id' w).mul (A_deriv z w) using 1
  try any_goals (funext _; rfl)
  unfold N₁
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem N₁_deriv (z w : ℝ) : HasDerivAt (N₁ z) (N₂ z w) w := by
  have h := (((hasDerivAt_id' w).mul ((hasDerivAt_id' w).const_sub z)).const_add 1)
  convert h.mul (A_deriv z w) using 1
  try any_goals (funext _; rfl)
  unfold N₂
  try simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.div_apply,Function.comp_apply]
  ring

theorem second_N {z l u w b H : ℝ} (hw : w ∈ Icc l u)
    (hu : u+1 ≤ z) (hb : |w| ≤ b)
    (hm : exp (z*u-u^2/2) ≤ H) :
    |N₂ z w| ≤ (2*(z-l)+b*((z-l)^2-1))*H := by
  have hw₁ : 1 ≤ z-w := by linarith only [hw.2,hu]
  have hw₂ : z-w ≤ z-l := by linarith only [hw.1]
  have hp : 0 ≤ (z-w)^2-1 := by nlinarith only [hw₁]
  have ha : A z w ≤ exp (z*u-u^2/2) := by
    apply exp_le_exp.mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hw.2) (show 0 ≤ 2*z-u-w by
      linarith only [hw.2,hu])]
  have h₁ : |2*(z-w)+w*((z-w)^2-1)| ≤ (2*(z-l)+b*((z-l)^2-1)) := by
    refine (abs_add_le ..).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by linarith only [hw₁])]
      linarith only [hw₂]
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul hb (sub_le_sub (pow_le_pow_left₀ (by linarith only [hw₁]) hw₂ 2) le_rfl)
      hp ((abs_nonneg _).trans hb)
  rw [N₂,abs_mul,abs_of_pos (show 0 < A z w from exp_pos _)]
  exact mul_le_mul h₁ (ha.trans hm) (exp_pos _).le ((abs_nonneg _).trans h₁)

theorem N_bound5 {w : ℝ} (hw : w ∈ Icc (-0.60:ℝ) 0.60) :
    |N₂ (44.59-35.90) w| ≤ 13000 := by
  refine le_trans (second_N hw (by norm_num) (abs_le.mpr hw)
    (exp_bound 5034000 154 1 (by decide) (by norm_num) (by decide +kernel))) ?_
  norm_num

theorem N_bound6 {w : ℝ} (hw : w ∈ Icc (-0.119:ℝ) 0.591) :
    |N₂ (47-44.609) w| ≤ 32 ∧ |N₂ (53-44.609) w| ≤ 7300 := by
  have hh : |w| ≤ 0.591 := abs_le.mpr ⟨by linarith only [hw.1],hw.2⟩
  constructor
  · refine le_trans (second_N hw (by norm_num) hh
      (exp_bound 1238441 35 10 (by decide) (by norm_num) (by decide +kernel))) ?_
    norm_num
  refine le_trans (second_N hw (by norm_num) hh
    (exp_bound 4784441 120 1 (by decide) (by norm_num) (by decide +kernel))) ?_
  norm_num

end Wits.Gaussian.V14.InlineTransfer
