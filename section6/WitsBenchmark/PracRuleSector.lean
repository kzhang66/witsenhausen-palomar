/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleMesh

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

open Real (sin cos)

theorem cosine_phase (hx : |x| ≤ 1.5) : 1/32 ≤ cos x := by
  have hh : |x/4| ≤ 3/8 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)];linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans hh) 2
  rw [sq_abs] at hs
  have he := Real.cos_two_mul' (x/4)
  rw [show (2:ℝ)*(x/4)=x/2 by ring] at he
  have hc : 23/32 ≤ cos (x/2) := by linarith only [hs,he,Real.sin_sq_add_cos_sq (x/4)]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 23/32) hc 2
  rw [← show 2*(x/2)=x by ring,Real.cos_two_mul]
  linarith only [hb]

def phasor (u : ℝ) (z : ℂ) := -(u:ℂ)^2/2+(u:ℂ)*(z/1040)
def wave (m u : ℝ) (z : ℂ) := (m:ℂ)*Complex.exp (phasor u z)
def common (z : ℂ) := (unitFactor:ℂ)/1040*Complex.exp (-(z/1040)^2/2)

variable {z : ℂ} {m : ℝ}

theorem arg_phase (hu : |u| ≤ 65) (hz : |z.im| ≤ 24) :
    |(phasor u z).im| ≤ 1.5 := by
  have he : (phasor u z).im = u*z.im/1040 := by
    simp [phasor,pow_two,Complex.div_im]
    ring
  rw [he,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1040)]
  exact (div_le_div_of_nonneg_right (mul_le_mul hu hz (abs_nonneg _) (by norm_num))
    (by norm_num)).trans (by norm_num)

theorem positive_real (hm : 0 ≤ m) (hu : |u| ≤ 65) (hz : |z.im| ≤ 24) :
    ‖wave m u z‖/32 ≤ (wave m u z).re := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm,Complex.norm_exp,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_re]
  have hh := mul_le_mul_of_nonneg_left (cosine_phase (arg_phase hu hz))
    (mul_nonneg hm (Real.exp_pos (phasor u z).re).le)
  linarith only [hh]

end Wits.Gaussian.Reference.Rule
