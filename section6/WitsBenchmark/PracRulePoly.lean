/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRuleBasis

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Reference.Rule
set_option maxHeartbeats 4000000
open Real (exp sqrt)
variable {x y a b r t u v p q B K D : ℝ} {i j n : ℕ} {f g : ℝ → ℝ}

def complexPoly : ℕ → List ℝ → ℂ → ℂ
  | _, [], _ => 0
  | n, u::us, z => (u:ℂ)*chebT n z+complexPoly (n+1) us z

def coeffMass : ℕ → List ℝ → ℝ
  | _, [] => 0
  | n, u::us => |u| * 7.2^n + coeffMass (n+1) us

theorem poly_diff (us : List ℝ) (n : ℕ) : Differentiable ℂ (complexPoly n us) := by
  induction us generalizing n with
  | nil => exact differentiable_const _
  | cons u us ih =>
    exact ((differentiable_const _).mul (diff_basis n)).add (ih _)

theorem poly_size {z : ℂ} (hz : ‖z‖ ≤ 3.5) (us : List ℝ) (n : ℕ) :
    ‖complexPoly n us z‖ ≤ coeffMass n us := by
  induction us generalizing n with
  | nil => simp [complexPoly,coeffMass]
  | cons u us ih =>
    rw [complexPoly,coeffMass]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left (basis_size hz _) (abs_nonneg _)) (ih _)

theorem poly_real (hx : x ∈ Icc (-1:ℝ) 1) (us : List ℝ) (n : ℕ) :
    complexPoly n us x = (cheb n us x:ℂ) := by
  induction us generalizing n with
  | nil => simp [complexPoly,cheb]
  | cons u us ih =>
    rw [complexPoly,cheb,ih,classical_basis hx]
    push_cast
    rfl

def boundedCoeffs : List ℝ → Prop
  | [] => True
  | u::us => |u|+size us < 65 ∧ coeffMass 1 us < 2

theorem small_real {us : List ℝ} (hu : boundedCoeffs us) (x : ℝ) :
    |cheb 0 us x| < 65 := by
  refine lt_of_le_of_lt (cheb_abs _ _ _) ?_
  cases us
  · norm_num [size]
  exact hu.1

theorem small_complex {us : List ℝ} (hu : boundedCoeffs us)
    {z : ℂ} (hz : ‖z‖ ≤ 3.5) :
    ‖complexPoly 0 us z‖ < 67 ∧ |(complexPoly 0 us z).im| < 2 := by
  cases us with
  | nil => norm_num [complexPoly]
  | cons u us =>
    have h0 : |u| < 65 := by
      have h1 := hu.1
      have h2 := (abs_nonneg _).trans (cheb_abs us 1 0)
      linarith
    have h1 := (poly_size hz us 1).trans_lt hu.2
    rw [complexPoly,chebT,mul_one]
    constructor
    · apply (norm_add_le _ _).trans_lt
      rw [Complex.norm_real,Real.norm_eq_abs]
      linarith
    rw [Complex.add_im,Complex.ofReal_im,zero_add]
    exact (Complex.abs_im_le_norm _).trans_lt h1

end Wits.Gaussian.Reference.Rule
