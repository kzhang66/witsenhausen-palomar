/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingWLeft_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem linear_mono (ha : 0 ≤ a) (hx : a ≤ x) (hb : 0 < b) (hy : b ≤ y)
    (hg : 0 < g) (ht : 0 ≤ t) (l : ℝ) :
    linearBill a g l b t ≤ linearBill x g l y t := by
  apply add_le_add (mul_le_mul_of_nonneg_right hx (by positivity))
  exact mul_le_mul (max_le_max (sub_le_sub_left (one_div_le_one_div_of_le hb hy) (1/l)) le_rfl)
    (pow_le_pow_left₀ ha hx _) (sq_nonneg _) (le_max_right _ _)

theorem quadratic_mono (hb : 0 < b) (hy : b ≤ y) (hl : y < l) (t : ℝ) :
    quadraticBill l b t ≤ quadraticBill l y t := by
  have hl' := hb.trans_le (hy.trans hl.le)
  unfold quadraticBill
  have := hb.trans_le hy
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy hl'.le) (sq_nonneg _))
    (sub_pos.mpr hl) (sub_le_sub_left hy l)

theorem bill_mono (ha : 0 ≤ a) (hx : a ≤ x) (hb : 0 < b) (hy : b ≤ y)
    (hg : 0 < g) (ht : 0 ≤ t) (l : ℝ) :
    bill a g l b t ≤ bill x g l y t := by
  have h₁ := linear_mono ha hx hb hy hg ht l
  by_cases h : y < l
  · rw [bill,if_pos (hy.trans_lt h),bill,if_pos h]
    exact min_le_min h₁ (quadratic_mono hb hy h t)
  rw [show bill x g l y t = _ from if_neg h]
  exact (bill_linear _ _ _ _ _).trans h₁

theorem cell_payment (hf : ∀ z, 0 < f z) (hm : Antitone f) (ht : 0 < t)
    (hg : 0 < g) (hl : 0 < l) (haz : a ≤ z) (hzb : z ≤ b)
    (hρ : φ 0 z ≤ ρ) (hx : f a ≤ x) :
    φ 0 z*charge f g l t z ≤ ρ*bill x g l (ratio t b) t := by
  have he := bill_mono (hf z).le ((hm haz).trans hx) (Real.exp_pos _)
    (ratio_mono ht.le hzb) hg ht.le l
  exact mul_le_mul hρ he
    (bill_sign (hf z).le (Real.exp_pos _) hl ht.le hg) ((phi_pos _ _).le.trans hρ)

theorem interval_payment (hf : ∀ z, 0 < f z) (hm : Antitone f) (ht : 0 < t)
    (hg : 0 < g) (hl : 0 < l) (hab : a ≤ b)
    (hρ : ∀ z ∈ Ioc a b, φ 0 z ≤ ρ) (hx : f a ≤ x) :
    (∫ z in a..b, φ 0 z*charge f g l t z) ≤ (b-a)*(ρ*bill x g l (ratio t b) t) := by
  rw [intervalIntegral.integral_of_le hab]
  have he := setIntegral_mono_on (s:=Ioc a b)
    (charge_int hf hm ht hl hg).integrableOn (integrable_const (ρ*bill x g l (ratio t b) t))
    measurableSet_Ioc (fun z hz => cell_payment hf hm ht hg hl hz.1.le hz.2 (hρ z hz) hx)
  simpa only [setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,max_eq_left (sub_nonneg.mpr hab)] using he

end Wits.Gaussian.V14.Saving
