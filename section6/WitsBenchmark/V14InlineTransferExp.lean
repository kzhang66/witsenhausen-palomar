/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoArrow_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open InlineE6

def pay (n : ℕ) := lowerPow (InlineE6.scale-n) Geo.repeats

theorem pay_le (n : ℕ) : (pay n:ℝ)/InlineE6.scale ≤ exp (-(n:ℝ)/1000000) := by
  apply le_trans (lowerPow_le ..)
  rcases le_total n InlineE6.scale with h|h
  · apply Geo.repeated_exp (by positivity)
    rw [Nat.cast_sub h,sub_div,div_self InlineE6.scale_pos.ne']
    unfold InlineE6.scale Geo.repeats
    norm_num
    ring
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,zero_pow (by positivity)]
  exact (exp_pos _).le

theorem exp_bound {x : ℝ} (n m l : ℕ) (hl : 0 < l)
    (hx : x ≤ (n:ℝ)/1000000) (hm : InlineE6.scale*l ≤ pay n*m) :
    exp x ≤ (m:ℝ)/l := by
  have h₁ : (InlineE6.scale:ℝ)*l ≤ (pay n:ℝ)*m := by exact_mod_cast hm
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ InlineE6.scale_pos).mp (pay_le n)) (Nat.cast_nonneg (α:=ℝ) m)
  have h₃ : (l:ℝ) ≤ exp (-(n:ℝ)/1000000)*m := by
    apply le_of_mul_le_mul_left _ InlineE6.scale_pos
    linarith only [h₁,h₂]
  rw [neg_div,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm] at h₃
  exact (exp_le_exp.mpr hx).trans ((le_div_iff₀ (by positivity : (0:ℝ) < l)).mpr h₃)

theorem exp_floor {x : ℝ} (n m l : ℕ) (hl : 0 < l)
    (hx : -(n:ℝ)/1000000 ≤ x) (hm : InlineE6.scale*m ≤ pay n*l) :
    (m:ℝ)/l ≤ exp x := by
  have h : (InlineE6.scale:ℝ)*m ≤ (pay n:ℝ)*l := by exact_mod_cast hm
  refine le_trans ?_ ((pay_le n).trans (exp_le_exp.mpr hx))
  rw [div_le_div_iff₀ (by positivity : (0:ℝ) < l) InlineE6.scale_pos,mul_comm]
  exact h

end Wits.Gaussian.V14.InlineTransfer
