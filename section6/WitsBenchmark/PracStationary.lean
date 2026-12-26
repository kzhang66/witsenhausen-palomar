/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTilt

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

variable {q : ℝ}
def penalty (d q z : ℝ) :=
  likelihood d z-d*z-(1+q*d^2)*ladder z
def quotient (d q z : ℝ) := (likelihood d z-1)^2/penalty d q z
def cq (d q : ℝ) := 1-∫ z, quotient d q z ∂noise
def adjustment (h : ℝ → ℝ) (d q z : ℝ) :=
  penalty d q z*h z^2-2*d*(likelihood d z-1)*h z

theorem tilted_identity (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) 0=0) (d q : ℝ) :
    Integrable (adjustment h d q) noise ∧
    R h d - (1+q*d^2)*balance h 0 = d^2+∫ z, adjustment h d q z ∂noise := by
  obtain ⟨h1,e1⟩ := tilt_risk hc hb hg d
  obtain ⟨h2,e2⟩ := score_integral hc hb hg
  obtain ⟨h3,e3⟩ := tilt_total d
  have h4 := account_int hc hb hg 0
  have he : adjustment h d q = fun z =>
      ((d-h z)^2*likelihood d z-d*score h z) -
      ((1+q*d^2)*account h 0 z+d^2*likelihood d z) := by
    funext z
    unfold adjustment penalty account score
    rw [zero_add]
    ring
  have hx := h1.sub (h2.const_mul d)
  have hy := (h4.const_mul (1+q*d^2)).add (h3.const_mul (d^2))
  rw [he]
  refine ⟨hx.sub hy,?_⟩
  erw [integral_sub hx hy,integral_sub h1 (h2.const_mul d),
    integral_add (h4.const_mul _) (h3.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,e1,e2,e3,ha]
  unfold balance
  ring

theorem tilt_lower (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : deriv (R h) 0=0)
    (hp : ∀ z, 0 < penalty d q z) (hi : Integrable (quotient d q) noise) :
    d^2*cq d q ≤ R h d-(1+q*d^2)*balance h 0 := by
  obtain ⟨hj,he⟩ := tilted_identity hc hb hg ha d q
  rw [he,cq,mul_sub,mul_one,sub_eq_add_neg,← neg_mul,← integral_const_mul]
  apply add_le_add (le_refl _)
  apply integral_mono (hi.const_mul _) hj
  intro z
  unfold adjustment quotient
  have hh := square_discount (B := d*(likelihood d z-1)) (hp z) (h z)
  convert hh using 1 <;> ring

end Wits.Gaussian.Local.Low
