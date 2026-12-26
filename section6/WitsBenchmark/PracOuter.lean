/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMix
public import WitsBenchmark.PracAccount

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

theorem mix_bound0 : 0.834*both 2.56 < 2.56*(98/75)^2 := by
  have h00 : off 2.25 2.25 0.53 0.53 0 2.56 ≤ 0.84872 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h01 : off 2.25 6.25 0.53 0.546 0 2.56 ≤ 0.5587 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h02 : off 6.25 6.25 0.546 0.546 0 2.56 ≤ 0.4465 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  have h10 : off 2.25 2.25 0.53 0.53 1 2.56 ≤ 0.76892 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h11 : off 2.25 6.25 0.53 0.546 1 2.56 ≤ 0.49494 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h12 : off 6.25 6.25 0.546 0.546 1 2.56 ≤ 0.39285 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  unfold both side
  norm_num
  linarith only [h00,h01,h02,h10,h11,h12]

theorem mix_bound1 : 0.834*both 16 < 16*(98/75)^2 := by
  have h00 : off 2.25 2.25 0.53 0.53 0 16 ≤ 9.61132 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h01 : off 2.25 6.25 0.53 0.546 0 16 ≤ 5.20888 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h02 : off 6.25 6.25 0.546 0.546 0 16 ≤ 3.94012 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  have h10 : off 2.25 2.25 0.53 0.53 1 16 ≤ 5.18515 := by
    apply off_check (D := 1.8708) <;> norm_num [ex,coef]
  have h11 : off 2.25 6.25 0.53 0.546 1 16 ≤ 2.44252 := by
    apply off_check (D := 2.7386) <;> norm_num [ex,coef]
  have h12 : off 6.25 6.25 0.546 0.546 1 16 ≤ 1.77041 := by
    apply off_check (D := 3.3911) <;> norm_num [ex,coef]
  unfold both side
  norm_num
  linarith only [h00,h01,h02,h10,h11,h12]

theorem price_bound (h1 : 2.56 ≤ x) (h2 : x ≤ 16) :
    0.834*both x < x*(98/75)^2 := by
  let a := (16-x)*25/336
  let b := (x-2.56)*25/336
  have ha : 0 ≤ a := by unfold a;linarith
  have hb : 0 ≤ b := by unfold b;linarith
  have hs : a+b=1 := by unfold a b;ring
  have he : a*2.56+b*16=x := by unfold a b;ring
  have h3 := convex_both ha hb hs 2.56 16
  rw [he] at h3
  rcases ha.eq_or_lt with h0|h0
  · have hb' : 0 < b := by linarith
    linarith only [h3,he,mul_le_mul_of_nonneg_left mix_bound0.le ha,mul_lt_mul_of_pos_left mix_bound1 hb']
  linarith only [h3,he,mul_lt_mul_of_pos_left mix_bound0 h0,mul_le_mul_of_nonneg_left mix_bound1.le hb]

theorem outer (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : R h a ≤ 0.16) (hl : 1.6 ≤ |u-a|) (hu : |u-a| ≤ 4) : 0.45 < R h u := by
  have h1 : 2.56 ≤ (u-a)^2 := by nlinarith [sq_abs (u-a)]
  have h2 : (u-a)^2 ≤ 16 := by nlinarith [sq_abs (u-a)]
  have hp : 0 ≤ both ((u-a)^2) := by unfold both side off;positivity
  obtain ⟨hv,hb',hg'⟩ := turn_growth hc hb hg (by norm_num : |(1:ℝ)|=1) a
  have hh := combined hv hb' hg' (u-a)
  rw [turn_risk hc (by norm_num),turn_risk hc (by norm_num),one_mul,one_mul,add_zero,add_sub_cancel] at hh
  by_contra! h0
  have hw : 2.4*R h a+R h u ≤ 0.834 := by linarith
  linarith only [hh,mul_le_mul_of_nonneg_right hw hp,price_bound h1 h2]

end Wits.Gaussian.Local.Low
