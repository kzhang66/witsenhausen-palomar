/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceLength
public import WitsBenchmark.PracBend_M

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
def SquareTest (A N : ℝ → ℝ) (cap : ℝ) :=
  (∀ z, 0 < A z) ∧ Integrable (fun z => N z ^ 2 / A z) noise ∧
    (∫ z, N z ^ 2 / A z ∂noise) ≤ cap

theorem SquareTest.bound {Q P F G : ℝ → ℝ} (hs : SquareTest Q P c)
    (h1 : Avg F x) (h2 : Avg G y) (w : ℝ → ℝ)
    (he : ∀ z, G z-F z = Q z*(w z)^2-2*P z*w z) : x-c ≤ y := by
  have h : Avg (fun z => P z^2/Q z) (∫ z, P z^2/Q z ∂noise) := ⟨hs.2.1,rfl⟩
  apply le_trans (sub_le_sub_left hs.2.2 x)
  apply (h1.minus h).mono h2
  intro z
  linarith only [he z,square_discount (B := P z) (hs.1 z) (w z)]

def shiftDen (d μ k ℓ θ z : ℝ) := likelihood d z*(k+μ*(z-d))+ℓ-θ*z
def shiftNum (d μ k θ z : ℝ) := likelihood d z*(μ+d*(k+μ*(z-d)))-θ

theorem avg_zero_risk (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) : Avg (fun z => (h z)^2) (R h 0) := by
  simpa only [zero_add,zero_sub,neg_sq,R,noise,Avg] using And.intro (R_integrable hc hb hg 0)
      (rfl : R h 0=R h 0)

theorem shift_dual (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hs : SquareTest (shiftDen d μ k ℓ θ) (shiftNum d μ k θ) c) :
    2*d*μ+d^2*k-c ≤ μ*deriv (R h) d+k*R h d+ℓ*R h 0-θ*deriv (R h) 0 := by
  have hr : Avg (fun z => (d-h z)^2*likelihood d z) (R h d) := tilt_risk hc hb hg d
  have ht : Avg (fun z => (z-d)*likelihood d z) 0 := by
    apply Avg.tilt (f := fun z => z-d) (by fun_prop)
    simpa only [add_sub_cancel_left,Avg] using (show Avg (fun z => z) 0 from Remote.centered_noise)
  have hv : Avg (likelihood d) 1 := tilt_total d
  have h1 := (hv.scale (2*d*μ+d^2*k)).plus (ht.scale (d^2*μ))
  rw [mul_one,mul_zero,add_zero] at h1
  have h2 := ((((avg_tiltDer hc hb hg d).scale μ).plus (hr.scale k)).plus
    ((avg_zero_risk hc hb hg).scale ℓ)).minus ((avg_score hc hb hg).scale θ)
  apply hs.bound h1 h2 h
  intro z
  unfold shiftDen shiftNum tiltDer score
  ring

end Wits.Gaussian.Local.Low
