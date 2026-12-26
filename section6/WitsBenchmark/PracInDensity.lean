/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInPdf

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {N M : ℤ}
theorem pdf_box (hi : |coord N| ≤ 8) :
    bell (coord N) ∈ Icc (pdf (downPdf N)) (pdf (upPdf N)) := by
  obtain ⟨hp,hl,hu⟩ := pdf_exponent hi
  have hd := Rise.num_pos (q:=pdfArg N) (by rw [pdf_coord];linarith only [sq_nonneg (coord N)])
  have hq := Rise.ratio_pos (-(pdfArg N))
  rw [bell_eq,Quad.shape]
  constructor
  · rw [pdf,downPdf,div_le_iff₀ (by norm_num)]
    apply le_trans (quotient_below (by rw [Int.cast_pow];positivity))
    rw [div_le_iff₀ (by rw [Int.cast_pow];positivity),Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat]
    have hs := mul_le_mul_of_nonneg_right factor_both.1
      (mul_nonneg (Real.exp_pos (-((coord N)^2/2))).le (pow_nonneg hq.le 16))
    linarith only [hs,hl]
  rw [pdf,upPdf,le_div_iff₀ (by norm_num)]
  apply le_trans _ (quotient_above (by rw [Int.cast_pow];positivity))
  rw [le_div_iff₀ (by rw [Int.cast_pow];positivity),Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_ofNat,
    Real.exp_neg]
  have he : (exp (coord N^2/2))⁻¹ * (Rise.P (pdfArg N):ℝ)^16 ≤ (Rise.Q (pdfArg N):ℝ)^16 :=
    (inv_mul_le_iff₀ (Real.exp_pos _)).mpr hu
  have hs := mul_le_mul_of_nonneg_right factor_both.2
    (mul_nonneg (inv_pos.mpr (Real.exp_pos (coord N^2/2))).le (pow_nonneg hd.le 16))
  linarith only [hs,he]

theorem density_ratio (hx : |x| ≤ 8) (hy : |y-x| ≤ 0.05) : bell y ≤ 2*bell x := by
  have h1 : x^2-y^2 ≤ 0.8 := by
    have h2 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h2
    linarith only [neg_le_abs (x*(y-x)),h2,sq_nonneg (y-x)]
  have h3 : exp (x^2/2-y^2/2) ≤ 2 := by
    have he := Real.add_one_le_exp (-(x^2/2-y^2/2))
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)] at he
    linarith only [he,mul_le_mul_of_nonneg_right h1 (Real.exp_pos (x^2/2-y^2/2)).le,Real.exp_pos (x^2/2-y^2/2)]
  rw [bell_eq,bell_eq,Quad.shape,Quad.shape,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ norm_pos.le
  apply le_trans _ (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
  rw [← Real.exp_add,show x^2/2-y^2/2 + -(x^2/2) = -(y^2/2) by ring]

end Wits.Gaussian.Local.Low.Incoming
