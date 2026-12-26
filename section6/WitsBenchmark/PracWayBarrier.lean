/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayGap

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

theorem ratio_after_gap (hm : Monotone h) (hd : Differentiable ℝ h)
    (hh : ∀ y, 0 ≤ deriv h y+h y*(h y+g))
    (hg : 0 < g) (hq : 0 < q) (h0 : -g/(1+q) ≤ h a) (hy : a ≤ y) :
    -g/(1+q*exp (g*(y-a))) ≤ h y := by
  have hp (z : ℝ) (hz : a ≤ z) : 0 < h z+g := by
    have h1 : -g < -g/(1+q) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [mul_pos hg hq]
    linarith only [h1,h0,hm hz]
  let F := fun z : ℝ => exp (g*(z-a)) * h z / (h z+g)
  have hF (z : ℝ) (hz : a ≤ z) :
      HasDerivAt F (exp (g*(z-a))*g*(deriv h z+h z*(h z+g))/(h z+g)^2) z := by
    have h1 := ((((hasDerivAt_id' z).sub_const a).const_mul g).exp.fun_mul (hd z).hasDerivAt).div
      ((hd z).hasDerivAt.add_const g) (hp z hz).ne'
    convert h1 using 1
    ring
  have h1 : F a ≤ F y := by
    rcases hy.eq_or_lt with rfl|hu
    · exact le_rfl
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F _ hu
      (fun t ht => (hF _ ht.1).continuousAt.continuousWithinAt)
      (fun t ht => hF t ht.1.le)
    have h2 : 0 ≤ exp (g*(z-a))*g*(deriv h z+h z*(h z+g))/(h z+g)^2 :=
      div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hg.le) (hh _)) (sq_nonneg _)
    rw [he,le_div_iff₀ (sub_pos.mpr hu),zero_mul] at h2
    exact sub_nonneg.mp h2
  have h2 : -1/q ≤ F a := by
    unfold F
    rw [sub_self,mul_zero,Real.exp_zero,one_mul,div_le_div_iff₀ hq (hp a le_rfl)]
    rw [div_le_iff₀ (by positivity)] at h0
    linarith only [h0]
  have h3 := h2.trans h1
  unfold F at h3
  rw [div_le_div_iff₀ hq (hp y hy)] at h3
  rw [div_le_iff₀ (by positivity)]
  linarith only [h3]

end Wits.Gaussian.Local.Low
