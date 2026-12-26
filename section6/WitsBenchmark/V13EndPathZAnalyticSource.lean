/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathZConstants
public import WitsBenchmark.V13EndPathZComplexT_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}


def complexNode (t : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  ((spanW t i/2:ℝ):ℂ)*z+(((t i.succ+t i.castSucc)/2:ℝ):ℂ)
def complexSource (t : Fin 14 → ℝ) (i : Fin 13) (z : ℂ) :=
  ((spanW t i/2*(unitFactor/5):ℝ):ℂ)*Complex.exp (-(complexNode t i z^2/50))

variable {t : Fin 14 → ℝ} {z : ℂ}

theorem node_imaginary (hl : 0 < spanW t i) (hu : spanW t i < 9.04) (hz : ‖z‖ ≤ 3.5) :
    |(complexNode t i z).im| ≤ 15.82 := by
  simp only [complexNode,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,abs_mul,abs_of_pos (by positivity : 0<spanW t i/2)]
  exact (mul_le_mul (div_le_div_of_nonneg_right hu.le (by norm_num))
    ((Complex.abs_im_le_norm _).trans hz) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem complex_exponent (z : ℂ) (hz : |z.im| ≤ 15.82) :
    (-(z^2/50)).re ≤ 15.82^2/50 := by
  have hh := sq_le_sq.mpr (show |z.im| ≤ |(15.82:ℝ)| by
    rw [abs_of_pos (by norm_num : (0:ℝ)<15.82)];exact hz)
  rw [Complex.neg_re,show (50:ℂ)=((50:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,
    pow_two,Complex.mul_re]
  nlinarith only [hh,sq_nonneg z.re]

theorem source_on_disk (hl : 0 < spanW t i) (hu : spanW t i < 9.04) (hz : ‖z‖ ≤ 3.5) :
    ‖complexSource t i z‖ < 60 := by
  have hp := norm_pos
  rw [complexSource,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    Complex.norm_exp]
  have hx := envelope_exp (complex_exponent _ (node_imaginary hl hu hz))
  exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hu.le (by norm_num))
    (div_le_div_of_nonneg_right density_limit (by norm_num)) (by positivity) (by norm_num))
    hx.le (by positivity) (by norm_num)).trans_lt (by norm_num)

theorem source_disk (hl : 0 < spanW t i) (hu : spanW t i < 9.04) :
    DiskBound (sourceW t i) (complexSource t i) 60 where
  diff := by
    unfold complexSource complexNode
    fun_prop
  bound := fun _ h => (source_on_disk hl hu h).le
  agrees := by
    intro x _
    have hh : complexNode t i x = ((pointW t i x:ℝ):ℂ) := by
      simp only [pointW,complexNode,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div]
    have hc : complexSource t i x = ((sourceW t i x:ℝ):ℂ) := by
      rw [complexSource,hh,sourceW,sourceShape,←mul_assoc]
      push_cast
      rfl
    rw [hc,Complex.ofReal_re]

end Wits.Gaussian.V13.FixedPath
