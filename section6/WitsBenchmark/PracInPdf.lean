/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInRaw
public import WitsBenchmark.PracRisePade
public import WitsBenchmark.PracWayTail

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
def coord (i : ℤ) := (i:ℝ)/40
def size (i : ℤ) := (i:ℝ)/1000
def pdf (i : ℤ) := (i:ℝ)/10000000000

theorem quotient_below (h : 0 < (M:ℝ)) : ((N/M:ℤ):ℝ) ≤ (N:ℝ)/M := by
  rw [le_div_iff₀ h]
  have hh : 0 < M := by exact_mod_cast h
  exact_mod_cast Int.ediv_mul_le N hh.ne'

theorem quotient_above (h : 0 < (M:ℝ)) : (N:ℝ)/M ≤ ((1+N/M:ℤ):ℝ) := by
  apply le_of_lt
  rw [div_lt_iff₀ h]
  have hh : 0 < M := by exact_mod_cast h
  exact_mod_cast show N < (1+N/M)*M from (by rw [add_comm (1:ℤ)];exact Int.lt_ediv_add_one_mul_self N hh)

theorem pdf_coord (i : ℤ) : Rise.point (pdfArg i) = (coord i)^2/8 := by
  unfold Rise.point pdfArg coord;push_cast;ring

theorem factor_both : unitFactor ∈ Icc (0.39894:ℝ) 0.39895 := by
  have h := TableBound.normal_box
  norm_num [TableBound.prec,TableBound.cHigh,TableBound.cLow] at h
  constructor <;> linarith only [h.1,h.2]

theorem pdf_exponent (hi : |coord N| ≤ 8) :
    0 < (Rise.P (-(pdfArg N)):ℝ) ∧
    (Rise.P (-(pdfArg N)):ℝ)^16 ≤
      exp (-((coord N)^2/2))*(Rise.Q (-(pdfArg N)):ℝ)^16 ∧
    (Rise.P (pdfArg N):ℝ)^16 ≤ exp ((coord N)^2/2)*(Rise.Q (pdfArg N):ℝ)^16 := by
  have hn : Rise.point (-(pdfArg N)) = -((coord N)^2/8) := by
    rw [← pdf_coord];simp [Rise.point,neg_div]
  have hu := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hu
  have hv := Rise.num_pos (q:=-pdfArg N) (by rw [hn];linarith only [hu])
  refine ⟨hv,?_,?_⟩
  · have h1 := Rise.exp_lower (-pdfArg N)
    rw [Int.cast_max,Int.cast_zero,max_eq_right hv.le,hn] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    rw [mul_pow,← pow_mul,← pow_mul,← Real.exp_nat_mul,
      show ((4:ℕ):ℝ) * -((coord N)^2/8) = -((coord N)^2/2) by push_cast;ring] at h2
    exact h2
  have h1 := Rise.exp_higher (q:=-pdfArg N) (by rw [hn];linarith only [hu,sq_nonneg (coord N)])
  rw [neg_neg,hn] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 4
  rw [mul_pow,← pow_mul,← pow_mul,← Real.exp_nat_mul,
    show ((4:ℕ):ℝ) * -((coord N)^2/8) = -((coord N)^2/2) by push_cast;ring,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)] at h2
  exact h2

end Wits.Gaussian.Local.Low.Incoming
