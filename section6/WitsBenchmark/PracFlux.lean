/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.LocalGeometry
public import Wits.StateModulus

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

def flux (k m y : ℝ) := unitFactor*exp (-(k*(m-y)^2)/2)

theorem flux_mass (hk : 0 < P₁) (m : ℝ) :
    Integrable (flux P₁ m) ∧ (∫ y, flux P₁ m y) = (sqrt P₁)⁻¹ := by
  have h := Real.sqrt_pos.mpr hk
  have he : flux P₁ m = fun y => gaussianPDFReal (sqrt P₁*m) 1 (sqrt P₁*y) := by
    funext y
    rw [flux,normalize,W,← mul_sub,mul_pow,Real.sq_sqrt hk.le]
  rw [he,Measure.integral_comp_mul_left (gaussianPDFReal (sqrt P₁*m) 1) (sqrt P₁),
    integral_gaussianPDFReal_eq_one _ one_ne_zero,smul_eq_mul,abs_of_pos (inv_pos.mpr h),mul_one]
  exact ⟨(integrable_comp_mul_left_iff _ h.ne').mpr (integrable_gaussianPDFReal _ _),rfl⟩

def moved (k a m : ℝ) := (2*k*m-a)/(2*k-1)
def exponent (k a m : ℝ) := k/(2*k-1)*(m-a)^2

theorem flux_square (hk : 0 < 2*P₁-1) (a m y : ℝ) :
    flux P₁ m y ^ 2 / φ a y =
      exp (exponent P₁ a m) * flux (2*P₁-1) (moved P₁ a m) y := by
  have he : -(P₁*(m-y)^2)/2+-(P₁*(m-y)^2)/2-(-((a-y)^2)/2) =
      exponent P₁ a m + -((2*P₁-1)*(moved P₁ a m-y)^2)/2 := by
    unfold moved exponent
    (field_simp; grind)
  have := norm_pos
  rw [flux,flux,φ,normalize,W,mul_pow,div_mul_eq_div_div,
    sq (exp _),← Real.exp_add,show unitFactor^2*exp (-(P₁*(m-y)^2)/2+-(P₁*(m-y)^2)/2)/unitFactor =
      unitFactor*exp (-(P₁*(m-y)^2)/2+-(P₁*(m-y)^2)/2) from by field_simp;try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.div_apply,Pi.inv_apply,Pi.smul_apply,Function.comp_apply];ring,
    mul_div_assoc,← Real.exp_sub,he,Real.exp_add]
  ring

theorem squared_mass (hk : 0 < 2*P₁-1) (a m : ℝ) :
    Integrable (fun y => flux P₁ m y ^ 2 / φ a y) ∧
    (∫ y, flux P₁ m y ^ 2 / φ a y) = exp (exponent P₁ a m)*(sqrt (2*P₁-1))⁻¹ := by
  obtain ⟨hi,he⟩ := flux_mass hk (moved P₁ a m)
  simp_rw [flux_square hk]
  rw [integral_const_mul,he]
  exact ⟨hi.const_mul _,rfl⟩

theorem weighted_square {p w : ℝ} (hp : 0 < p) (hw : 0 < w) (y s e : ℝ) :
    2*s*e*y-s^2/p*(y^2/w) ≤ p*(e^2*w) := by
  field_simp
  linarith [sq_nonneg (p*w*e-s*y)]

theorem paired {F : ℝ → ℝ} (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (hl : 0 < l) (hr : 0 < r)
    (hi : Integrable F) (ha : Integrable (fun y => F y^2/φ a y))
    (hu : Integrable (fun y => F y^2/φ u y)) (s : ℝ) :
    2*s*(u-a)*(∫ y, F y)-(s^2/l)*(∫ y, F y^2/φ a y)-(s^2/r)*(∫ y, F y^2/φ u y) ≤
      l*R h a+r*R h u := by
  have h1 := translated_int a hc.measurable (R_integrable hc hb hg a)
  have h2 := translated_int u hc.measurable (R_integrable hc hb hg u)
  have hi' : Integrable (fun y => 2*s*(u-a)*F y-s^2/l*(F y^2/φ a y)) :=
    (hi.const_mul _).sub (ha.const_mul _)
  rw [translated a hc.measurable,translated u hc.measurable,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_sub (hi.const_mul _) (ha.const_mul _),← integral_sub
      hi' (hu.const_mul _),← integral_add
      (h1.const_mul l) (h2.const_mul r)]
  apply integral_mono (hi'.sub (hu.const_mul _))
    ((h1.const_mul _).add (h2.const_mul _))
  intro y
  have h3 := weighted_square hl (phi_pos a y) (F y) s (h y-a)
  have h4 := weighted_square hr (phi_pos u y) (F y) s (u-h y)
  simp only [Pi.sub_apply,Pi.add_apply]
  unfold φ at *
  linarith only [h3,h4]

theorem energy {A B C : ℝ} (hb : 0 < B) (h : ∀ s : ℝ, 2*s*A-s^2*B ≤ C) :
    A^2 ≤ C*B := by
  have ht := h (A/B)
  rw [← div_le_iff₀ hb]
  exact le_trans (le_of_eq (by field_simp;ring)) ht

theorem convex_exp (h1 : 0 ≤ α) (h2 : 0 ≤ β) (h3 : α+β = 1) (k x y : ℝ) :
    exp (k*(α*x+β*y)) ≤ α*exp (k*x)+β*exp (k*y) := by
  rw [show k*(α*x+β*y) = α*(k*x)+β*(k*y) by ring]
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) h1 h2 h3

def ex (x : ℝ) :=
  (let y := x/8
   1+y+y^2/2+y^3/6+y^4/24+y^5/120+y^6/720+y^7*8/(5040*7))^8

theorem ex_bound (hx : 0 ≤ x) (hu : x ≤ 8) : exp x ≤ ex x := by
  have h := Real.exp_bound' (x := x/8) (by linarith) (by linarith) (by decide : 0 < 7)
  conv_lhs => rw [show x = (8:ℕ)*(x/8) by norm_num;ring,Real.exp_nat_mul]
  have h1 := pow_le_pow_left₀ (Real.exp_pos _).le h 8
  convert h1 using 1
  unfold ex
  norm_num [Finset.sum_range_succ,Nat.factorial]

end Wits.Gaussian.Local.Low
