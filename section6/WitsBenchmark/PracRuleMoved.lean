/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleShift
public import WitsBenchmark.PracRuleInf

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

theorem effort_move (hx : |x| ≤ 94) (hu : |u| ≤ 65) :
    |0.04*(snapped u-snapped x)^2-0.04*(u-x)^2| ≤ 30*unitErr := by
  have hx' := round_width x
  have hu' := round_width u
  have ha : |(snapped u-snapped x)-(u-x)| ≤ 2*unitErr := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hx').1,(abs_le.mp hx').2,
      (abs_le.mp hu').1,(abs_le.mp hu').2]
  have hb : |(snapped u-snapped x)+(u-x)| ≤ 320 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hu).1,(abs_le.mp hu).2,unit_small]
  rw [← mul_sub,show (snapped u-snapped x)^2-(u-x)^2 =
      ((snapped u-snapped x)-(u-x))*((snapped u-snapped x)+(u-x)) by ring]
  rw [abs_mul,abs_mul]
  have hh := mul_le_mul ha hb (abs_nonneg _) (by linarith [unit_positive])
  rw [abs_of_pos (by norm_num : (0:ℝ)<0.04)]
  linarith only [hh,unit_positive]

theorem changed_row (hf : Receiver f) (hx : |x| ≤ 94) (hu : |u| ≤ 65) :
    |row 0.04 (R f) (snapped x) (snapped u)-row 0.04 (R f) x u| ≤ 2*10^9*unitErr := by
  rw [row,row,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  have h1 := effort_move hx hu
  have h2 := risk_move hf.1 hf.2 hu (round_width u)
  linarith only [h1,h2,unit_positive]

theorem bounded_row (hf : Receiver f) (hx : |x| ≤ 94) (hu : |u| ≤ 65) :
    |row 0.04 (R f) x u| ≤ 20000 := by
  have hh := norm_risk hf.2 (u:ℂ)
  rw [risk_on_real hf.1,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
      Complex.ofReal_im] at hh
  have ht := pow_le_pow_left₀ (abs_nonneg _) ((abs_sub u x).trans (add_le_add hu hx)) 2
  rw [sq_abs] at ht
  have hr := pow_le_pow_left₀ (abs_nonneg _ |>.trans (le_add_of_nonneg_right
    (by norm_num : (0:ℝ) ≤ 65))) (add_le_add hu (le_refl (65:ℝ))) 2
  norm_num at hh
  unfold row
  rw [abs_of_nonneg (add_nonneg (by positivity) (R_nn _ _))]
  linarith only [hh,hr,ht,le_abs_self (R f u)]

end Wits.Gaussian.Reference.Rule
