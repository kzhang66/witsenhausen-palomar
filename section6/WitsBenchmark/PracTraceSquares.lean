/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTraceDual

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

def effortDen (d ℓ θ z : ℝ) := likelihood d z+ℓ-θ*z
def effortNum (d ℓ θ z : ℝ) := d*(ℓ-θ*z)+θ

theorem effort_dual (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hs : SquareTest (effortDen d ℓ θ) (effortNum d ℓ θ) c) :
    ℓ*d^2+2*d*θ-c ≤ R h d+ℓ*R h 0-θ*deriv (R h) 0 := by
  have hr : Avg (fun z => (d-h z)^2*likelihood d z) (R h d) := tilt_risk hc hb hg d
  have hz : Avg (fun z => z) 0 := Remote.centered_noise
  have h1 := (avg_const (ℓ*d^2+2*d*θ)).minus (hz.scale (θ*d^2))
  rw [mul_zero,sub_zero] at h1
  have h2 := (hr.plus ((avg_zero_risk hc hb hg).scale ℓ)).minus ((avg_score hc hb hg).scale θ)
  apply hs.bound h1 h2 (fun z => d-h z)
  intro z
  unfold effortDen effortNum score
  ring

def curveDen (d ℓ t z : ℝ) := (z^2-1)/2+t*z+ℓ*likelihood (-d) z
def curveNum (d ℓ t z : ℝ) := z+t-ℓ*d*likelihood (-d) z

theorem curve_dual (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hs : SquareTest (curveDen d ℓ t) (curveNum d ℓ t) c) :
    1+ℓ*d^2-c ≤ deriv (deriv (R h)) 0/2+ℓ*R h (-d)+t*deriv (R h) 0 := by
  have hr : Avg (fun z => (-d-h z)^2*likelihood (-d) z) (R h (-d)) := tilt_risk hc hb hg (-d)
  have hv : Avg (likelihood (-d)) 1 := tilt_total _
  have h1 := (avg_const 1).plus (hv.scale (ℓ*d^2))
  rw [mul_one] at h1
  have h2 := ((avg_bend hc hb hg).plus (hr.scale ℓ)).plus ((avg_score hc hb hg).scale t)
  apply hs.bound h1 h2 h
  intro z
  unfold bend curveDen curveNum score
  ring

theorem turn_right_formula (hc : Continuous h) (hf : Forced (R h)) (a x : ℝ) :
    R (turn h a 1) x = R h (a+x) ∧ deriv (R (turn h a 1)) x = deriv (R h) (a+x) ∧
      deriv (deriv (R (turn h a 1))) x = deriv (deriv (R h)) (a+x) := by
  have h1 : R (turn h a 1) = path (R h) a 1 := funext (turn_risk hc (by norm_num) a)
  have h2 : deriv (R (turn h a 1)) = path (deriv (R h)) a 1 := by
    rw [h1]
    ext y
    rw [path_deriv hf.diff,one_mul,path]
  exact ⟨by rw [h1,path,one_mul],by rw [h2,path,one_mul],by rw [h2,path_deriv hf.diff₂,one_mul,one_mul]⟩

end Wits.Gaussian.Local.Low
