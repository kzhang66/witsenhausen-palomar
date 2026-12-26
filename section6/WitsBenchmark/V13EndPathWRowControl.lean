/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndPathWTruncate

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.FixedPath
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11 Flow

variable {θ x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}
variable {T : ℝ → ℝ} {L : Fin 13 → ℝ}
variable {y u b c : ℝ} {j : Fin 48}

variable {h : ℝ → ℝ} {z w : ℂ} {R : ℝ}

def rowPart (force : Bool) (h : ℝ → ℝ) (u y : ℝ) :=
  (if force then forceFactor u y (h y) else lossFactor u (h y))*gauss (y-u)
def row0 (force : Bool) (h : ℝ → ℝ) (x u : ℝ) :=
  if force then rowSlope 0.04 h x u else rowPrice 0.04 h x u
def shortRow (force : Bool) (h : ℝ → ℝ) (x u : ℝ) :=
  0.04*(if force then u-x else (u-x)^2) + ∫ y in (-60:ℝ)..60, rowPart force h u y

theorem real_row (force : Bool) (h : ℝ → ℝ) (x u : ℝ) :
    row0 force h x u = 0.04*(if force then u-x else (u-x)^2) + ∫ y, rowPart force h u y := by
  cases force <;> rfl

theorem part_cast (force : Bool) (h : ℝ → ℝ) (u y : ℝ) :
    (rowPart force h u y:ℂ) = integrandC force h u y := by
  rw [integrandC,←Complex.ofReal_sub y u,real_phi]
  unfold rowPart
  cases force <;> simp [integrandFactor,forceFactor,lossFactor]

theorem real_major (force : Bool) (hh : |h y| ≤ 45) (hu : |u| ≤ 45) :
    |rowPart force h u y| ≤ gauss (y-u)*8200+gauss (y-u)*(y-u)^2*1050 := by
  have he := (abs_sub _ _).trans ((add_le_add hu hh).trans (by norm_num : (45:ℝ)+45≤90))
  have hb : |if force then forceFactor u y (h y) else lossFactor u (h y)| ≤
      8200+(y-u)^2*1050 := by
    split
    · rw [forceFactor,abs_mul]
      refine (mul_le_mul he (abs_add_le _ _) (abs_nonneg _) (by norm_num)).trans ?_
      rw [abs_one,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hx : |y-u| ≤ 1+(y-u)^2/4 := by
        nlinarith [sq_nonneg (|y-u|-2),sq_abs (y-u)]
      linarith [mul_le_mul he hx (abs_nonneg _) (by norm_num),sq_nonneg (y-u)]
    · rw [lossFactor,abs_pow]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) he 2,sq_nonneg (y-u)]
  rw [rowPart,abs_mul,abs_of_pos (bell_positive (y-u))]
  exact (mul_le_mul_of_nonneg_right hb (bell_positive _).le).trans_eq (by ring)

def realBase (u y : ℝ) :=
  gauss (y-u)*8200+gauss (y-u)*(y-u)^2*1050

theorem real_base_integral (u : ℝ) :
    Integrable (realBase u) ∧ (∫ y, realBase u y) = 9250 := by
  have hp : Integrable (fun y => gauss (y-u)) := by
    simp_rw [gauss_eq]
    exact integrable_gaussianPDFReal _ _
  have hm : Integrable (fun y => gauss (y-u)*(y-u)^2) :=
    shift_integrable u (Growth.id.sub (Growth.con u)).sq
  have h₁ : (∫ y, gauss (y-u)) = 1 := by
    simp_rw [gauss_eq]
    exact integral_gaussianPDFReal_eq_one _ one_ne_zero
  have h₂ : (∫ y, gauss (y-u)*(y-u)^2) = 1 := by
    rw [integral_sub_right_eq_self (fun y => gauss y*y^2) u]
    have he := unit_second.2
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at he
    simp only [smul_eq_mul,←gauss_eq,sub_zero] at he
    exact he
  refine ⟨(hp.mul_const _).add (hm.mul_const _),?_⟩
  unfold realBase
  rw [integral_add (hp.mul_const _) (hm.mul_const _),integral_mul_const,
    integral_mul_const,h₁,h₂]
  norm_num

end Wits.Gaussian.V13.FixedPath
