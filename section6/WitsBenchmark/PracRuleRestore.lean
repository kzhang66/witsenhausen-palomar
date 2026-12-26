/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleTangent

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Central Local.Numbers

def core := Icc (-70.5:ℝ) 70.5
def missing := 0.08*4.2*(4970.25*exp (-99.405))*(8/11)

theorem bound_row (hf : Receiver f) (hx : 70.5 < |x|) :
    row 0.04 (R f) x (I94 x) ≤ 4.2*x^2 := by
  have hr : R f (I94 x) ≤ (141:ℝ)^2 := by
    unfold R
    refine le_trans (b:=∫ _ : ℝ, (141:ℝ)^2 ∂noise) ?_ ?_
    · apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      refine .of_forall fun z => ?_
      have hh := (abs_sub (I94 x) (f (I94 x+z))).trans
        (add_le_add (reference_bound _) (hf.2 _))
      simpa only [sq_abs,show (76:ℝ)+65=141 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    simp
  have he := pow_le_pow_left₀ (abs_nonneg _) (reference_bound x) 2
  have ha := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 70.5) hx.le 2
  rw [sq_abs] at he ha
  unfold row
  nlinarith only [hr,he,ha,sq_nonneg (I94 x+x)]

theorem ray_both (hx : x ∈ coreᶜ) :
    exp (-x^2/50)*x^2 ≤ 4970.25*exp (-99.405)*(ray x+ray (-x)) := by
  have ha : x < -70.5 ∨ 70.5 < x := by
    by_contra! hn;exact hx hn
  rcases ha with h|h
  · have hh := ray_upper (show 70.5 < -x by linarith)
    rw [neg_sq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (ray_pos _)) (by positivity))
  exact (ray_upper h).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (ray_pos _)) (by positivity))

theorem omitted_payment (hf : Receiver f) (hx : x ∈ coreᶜ) :
    payAt I94 f x ≤ 0.08*4.2*(4970.25*exp (-99.405))*(ray x+ray (-x)) := by
  have hu : 70.5 < |x| := lt_of_not_ge fun h => hx (abs_le.mp h)
  have hg : dens classical x ≤ 0.08 * exp (-x^2/50) := by
    rw [source_density (by rfl),div_eq_mul_inv,neg_div,Real.exp_neg]
    exact mul_le_mul_of_nonneg_right (by linarith [Local.Low.GridBound.unit_upper])
      (by positivity)
  rw [payAt]
  apply le_trans (mul_le_mul_of_nonneg_left (bound_row hf hu) (gaussianPDFReal_nonneg ..))
  apply le_trans (mul_le_mul_of_nonneg_right hg (by positivity))
  exact le_trans (le_of_eq (by ring :
    0.08*exp (-x^2/50)*(4.2*x^2) = (0.08*4.2)*(exp (-x^2/50)*x^2)))
    ((mul_le_mul_of_nonneg_left (ray_both hx) (by norm_num : (0:ℝ) ≤ 0.08*4.2)).trans_eq
      (mul_assoc _ _ _).symm)

end Wits.Gaussian.Reference.Rule
