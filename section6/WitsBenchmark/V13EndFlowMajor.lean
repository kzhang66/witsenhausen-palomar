/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowBound

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def gaussianCap (R y : ℝ) := R*unitFactor * Real.exp (R^2/2) * Real.exp (-(y^2)/4)
def polyCap (R : ℝ) := (2*R)^2 + R*(2*R)*(2+2*R*(1+R))
def cap (R y : ℝ) := (polyCap R * (1+y^2)) * gaussianCap R y

theorem cap_int (R : ℝ) : Integrable (cap R) := by
  have h₀ := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
  have h₂ : Integrable (fun y : ℝ => y^2*Real.exp (-(1/4)*y^2)) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)
        (by norm_num : (-1:ℝ)<((2:ℕ):ℝ))
  refine ((h₀.add h₂).const_mul (polyCap R*(R*unitFactor * Real.exp (R^2/2)))).congr
    (.of_forall fun y => ?_)
  simp only [Pi.add_apply,cap,gaussianCap]
  ring_nf

theorem cap_nonneg (h : 1 ≤ R) (y : ℝ) : 0 ≤ cap R y := by
  have hr : 0 < R := by linarith
  have := norm_pos
  unfold cap polyCap gaussianCap
  positivity

theorem density_cap {c : Cell} {x : ℝ} (h : sizeAt c f t x ≤ R) (y : ℝ) :
    |density c f y 0 t x| ≤ gaussianCap R y := by
  obtain ⟨_,_,_,_,hv,hf⟩ := size_fields h
  have he := pow_le_pow_left₀ (abs_nonneg _) hv 2
  rw [sq_abs] at he
  have hd : Real.exp (-((y-val c t x)^2/2)) ≤ Real.exp (R^2/2)*Real.exp (-(y^2)/4) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith [sq_nonneg (y-2*val c t x)]
  rw [density,gauss,zed,mul_zero,add_zero,abs_mul,abs_of_pos (mul_pos norm_pos (Real.exp_pos _))]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hd norm_pos.le) hf (abs_nonneg _)
    (mul_nonneg norm_pos.le (by positivity))).trans_eq (by unfold gaussianCap;ring)

theorem point_cap {c : Cell} {x b : ℝ} (hr : 1 ≤ R) (h : sizeAt c f t x ≤ R)
    (hb : |b| ≤ R) (y : ℝ) : ‖loss c f y b t x‖ ≤ cap R y ∧
    ‖force c f y b t x‖ ≤ cap R y := by
  obtain ⟨hq,_,_,_,hv,_⟩ := size_fields h
  have hp : 0 < R := by linarith
  have he : |val c t x-b| ≤ 2*R := (abs_sub _ _).trans (by linarith)
  have hz : |y-val c t x| ≤ (1+R)*(1+y^2) := by
    refine (abs_sub _ _).trans ?_
    nlinarith [sq_nonneg (|y|-1),sq_abs y,mul_nonneg hp.le (sq_nonneg y)]
  have hu : |2+(val c t x-b)*(y-val c t x)| ≤ (2+2*R*(1+R))*(1+y^2) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
    linarith only [sq_nonneg y,mul_le_mul he hz (abs_nonneg _) (by positivity)]
  have h₁ : (2*R)^2 ≤ polyCap R :=
    le_add_of_nonneg_right (by positivity)
  have h₂ : R*(2*R)*(2+2*R*(1+R)) ≤ polyCap R := le_add_of_nonneg_left (sq_nonneg _)
  have hi : 0 ≤ polyCap R := (sq_nonneg _).trans h₁
  constructor
  · rw [Real.norm_eq_abs,loss,abs_mul,abs_pow,cap]
    refine mul_le_mul ?_ (density_cap h y) (abs_nonneg _) (by positivity)
    exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans
      (h₁.trans (le_mul_of_one_le_right hi (by nlinarith [sq_nonneg y])))
  · rw [Real.norm_eq_abs,force,abs_mul,abs_mul,abs_mul,cap]
    refine mul_le_mul ?_ (density_cap h y) (abs_nonneg _) (by positivity)
    refine (mul_le_mul (mul_le_mul hq he (abs_nonneg _) hp.le) hu (abs_nonneg _)
      (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end Wits.Gaussian.V13.Flow
