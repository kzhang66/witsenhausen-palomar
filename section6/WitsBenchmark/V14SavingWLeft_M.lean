/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14SavingCharge

@[expose] public section

/-! ### V14SavingWLeft -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem left_payment (ht : 0 < t) (hl : exp (-2.74*t) < l) (hl₁ : l ≤ 1) (hz : z ≤ -5) :
    ratio t z < l ∧ quadraticBill l (ratio t z) t ≤ t/(5-2.74) ∧
      t/(5-2.74) < 0.45*t := by
  have hb : 0 < ratio t z := Real.exp_pos _
  have h₁ : ratio t z*exp ((5-2.74)*t) < l := by
    rw [ratio,←Real.exp_add]
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hz ht.le])) hl
  have h₃ : 1+(5-2.74)*t ≤ exp ((5-2.74)*t) := by
    simpa only [add_comm] using Real.add_one_le_exp ((5-2.74)*t)
  have h₄ := (mul_le_mul_of_nonneg_left h₃ hb.le).trans_lt h₁
  have h₅ : ratio t z < l := by nlinarith only [h₄,mul_pos hb ht]
  refine ⟨h₅,?_,(div_lt_iff₀ (by norm_num : (0:ℝ)<5-2.74)).mpr (by linarith)⟩
  unfold quadraticBill
  rw [div_le_div_iff₀ (sub_pos.mpr h₅) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_left h₄.le ht.le,
    mul_nonneg (sub_nonneg.mpr hl₁) (show 0 ≤ ratio t z*t^2 by positivity)]

theorem left_charge (ht : 0 < t) (hl : exp (-2.74*t) < l) (hl₁ : l ≤ 1)
    (hz : z ≤ -5) (f : ℝ → ℝ) (g : ℝ) : charge f g l t z < 0.45*t := by
  obtain ⟨h₁,h₂,h₃⟩ := left_payment ht hl hl₁ hz
  rw [charge,bill,if_pos h₁]
  exact (min_le_right _ _).trans_lt (h₂.trans_lt h₃)

end Wits.Gaussian.V14.Saving
end
end

/-! ### V14SavingWRight -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

theorem exp_twenty : 10.4*3.01*exp (-3.5*5.8) < 0.000001 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (by linarith only [Real.exp_one_gt_d9] : 2.7 ≤ exp 1) 20
  rw [← Real.exp_nat_mul] at h
  have hl := h.trans (Real.exp_le_exp.mpr (by norm_num : (↑(20:ℕ):ℝ)*1 ≤ 3.5*5.8))
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  norm_num at hl
  linarith only [hl]

theorem last_trial (hg : 3.5 ≤ g) (hg' : g ≤ 10.4) (ha : 0 < a) (ha' : a ≤ 3.01)
    (hx : x ≤ -0.8) (hb : f 5 ≤ g*a*exp (-g*(5-x))) :
    f 5 ≤ 10.4*3.01*exp (-3.5*5.8) := by
  have h : 0 < g := by linarith
  refine hb.trans (mul_le_mul (mul_le_mul hg' ha' ha.le (by norm_num)) ?_
    (Real.exp_pos _).le (by norm_num))
  exact Real.exp_le_exp.mpr (by nlinarith only [hg,hx,mul_nonneg h.le (show 0 ≤ -0.8-x by linarith only [hx])])

theorem bill_linear (a g l b t : ℝ) : bill a g l b t ≤ linearBill a g l b t := by
  unfold bill
  split_ifs
  · exact min_le_left _ _
  exact le_rfl

theorem right_charge (hm : Antitone f) (hf : ∀ z, 0 < f z) (hg : 3.5 ≤ g)
    (ht : 0.025 ≤ t) (ht' : t ≤ 1) (hl : 1/16 < l) (hz : 5 ≤ z)
    (hb : f 5 ≤ 10.4*3.01*exp (-3.5*5.8)) : charge f g l t z < 0.01*t := by
  have h := (hm hz).trans (hb.trans exp_twenty.le)
  have h₁ : t^2/g ≤ t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have h₂ : max (1/l-1/ratio t z) 0 ≤ 16 := by
    have h₃ : 0 < ratio t z := Real.exp_pos _
    exact max_le ((sub_le_self _ (by positivity)).trans
      ((div_le_iff₀ (by linarith : 0 < l)).mpr (by linarith))) (by norm_num)
  apply lt_of_le_of_lt (bill_linear _ _ _ _ _)
  unfold linearBill
  have h₄ := mul_le_mul_of_nonneg_left h₁ (hf z).le
  have h₅ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg (f z))
  have h₆ := pow_le_pow_left₀ (hf z).le h 2
  linarith only [ht,h₄,h₅,h₆,mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ t)]

end Wits.Gaussian.V14.Saving
end
end
