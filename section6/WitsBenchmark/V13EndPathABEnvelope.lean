/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathABActual

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ : ℝ} {i : Fin 13} {v : Fin 14 → ℝ}

open Complex (I)
variable {ι : Type} [Fintype ι] {m U : ι → ℝ}
variable {x t y u w a b c l r : ℝ} {z : ℂ}

def yStrip (x t : ℝ) := (x:ℂ)+t*I
def stripRow (q : Bool) (m U : ι → ℝ) (u : ℝ) (z : ℂ) :=
  integrandFactor q ((u:ℂ)-cReceiver m U z) (z-u)*complexPhi (z-u)

theorem yStrip_values (x t : ℝ) : (yStrip x t).re = x ∧ (yStrip x t).im = t :=
  by simp [yStrip]

theorem gaussian_scale (ht : |t| ≤ 0.084) :
    Real.exp (t^2/2) ≤ 1.005 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hh
  refine (Real.exp_le_exp.mpr (by linarith only [hh] : t^2/2 ≤ 0.004)).trans ?_
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)

theorem weighted_factor (q : Bool) {e z : ℂ} {d : ℝ} (he : ‖e‖ ≤ 252) (hz : ‖z‖ ≤ |d|+0.084) :
    ‖integrandFactor q e z‖*1.005 ≤ 75000+d^2*25000 := by
  cases q
  · rw [integrandFactor,if_neg (by decide),norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg d]
  rw [integrandFactor,if_pos rfl,norm_mul]
  have hh := mul_le_mul he (norm_add_le (1:ℂ) (e*z/2)) (norm_nonneg _) (by norm_num)
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat] at hh
  have hl : 2*|d| ≤ 1+d^2 := by nlinarith only [sq_nonneg (|d|-1),sq_abs d]
  linarith only [hh,hl,mul_le_mul he hz (norm_nonneg _) (by norm_num),sq_nonneg d]

theorem strip_dominance (h : StripData m U) (hu : |u| ≤ 45) (ht : |t| ≤ 0.084)
    (q : Bool) (x : ℝ) :
    ‖stripRow q m U u (yStrip x t)‖ ≤ 1.25*polyMajor u x := by
  have he : ‖(u:ℂ)-cReceiver m U (yStrip x t)‖ ≤ 252 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith only [hu,receiver_modulus h (z:=yStrip x t) (by rwa [(yStrip_values _ _).2])]
  have hz : ‖yStrip x t-u‖ ≤ |x-u|+0.084 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im,(yStrip_values _ _).1,(yStrip_values _ _).2,
      Complex.ofReal_im,Complex.ofReal_re,sub_zero]
    linarith only [ht]
  rw [stripRow,norm_mul,exact_envelope,Complex.sub_re,Complex.sub_im,(yStrip_values _ _).1,
    (yStrip_values _ _).2,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    mul_left_comm,←mul_assoc,mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (gaussian_scale ht) (norm_nonneg _)).trans
      (weighted_factor q he hz)) (bell_positive _).le).trans ?_
  unfold polyMajor
  exact le_of_eq (by ring)

end Wits.Gaussian.V13.FixedPath
