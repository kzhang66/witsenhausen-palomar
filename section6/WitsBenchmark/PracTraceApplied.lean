/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceSquares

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

variable {b : ℝ}

variable {q c μ₀ δ : ℝ}

variable {t θ ρ μ ℓ : ℝ}

theorem real_shift (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hs : SquareTest (shiftDen d μ k ℓ θ) (shiftNum d μ k θ) c) (a : ℝ) :
    2*d*μ+d^2*k-c ≤ μ*deriv (R h) (a+d)+k*R h (a+d)+ℓ*R h a-θ*deriv (R h) a := by
  obtain ⟨hc',hb',hg'⟩ := turn_growth hc hb hg (e:=1) (by norm_num) a
  have he := shift_dual hc' hb' hg' hs
  have hf := forced hc hm hb hg
  have h0 := turn_right_formula hc hf a 0
  have h1 := turn_right_formula hc hf a d
  rwa [h1.2.1,h1.1,h0.1,h0.2.1,add_zero] at he

theorem real_effort (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hs : SquareTest (effortDen d ℓ θ) (effortNum d ℓ θ) c) (a : ℝ) :
    ℓ*d^2+2*d*θ-c ≤ R h (a+d)+ℓ*R h a-θ*deriv (R h) a := by
  obtain ⟨hc',hb',hg'⟩ := turn_growth hc hb hg (e:=1) (by norm_num) a
  have he := effort_dual hc' hb' hg' hs
  have hf := forced hc hm hb hg
  have h0 := turn_right_formula hc hf a 0
  have h1 := turn_right_formula hc hf a d
  rwa [h1.1,h0.1,h0.2.1,add_zero] at he

theorem real_curve (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hs : SquareTest (curveDen d ℓ t) (curveNum d ℓ t) c) (a : ℝ) :
    1+ℓ*(d^2-R h a)-t*deriv (R h) (a+d)-c ≤ deriv (deriv (R h)) (a+d)/2 := by
  obtain ⟨hc',hb',hg'⟩ := turn_growth hc hb hg (e:=1) (by norm_num) (a+d)
  have he := curve_dual hc' hb' hg' hs
  have hf := forced hc hm hb hg
  have h0 := turn_right_formula hc hf (a+d) 0
  have h1 := turn_right_formula hc hf (a+d) (-d)
  rw [h1.1,h0.2.1,h0.2.2,add_zero,add_neg_cancel_right] at he
  linarith only [he]

end Wits.Gaussian.Local.Low
