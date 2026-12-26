/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracTracePrice_M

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

open scoped Real
theorem small_support (hz : 0 ≤ z) (hz' : z ≤ 0.41) : 0.96*z ≤ sin z := by
  have he := Real.sin_bound (x:=z) (by rw [abs_of_nonneg hz];linarith)
  rw [abs_of_nonneg hz] at he
  have h2 := pow_le_pow_left₀ hz hz' 2
  have h3 := pow_le_pow_left₀ hz hz' 4
  linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_left h2 hz,
    mul_le_mul_of_nonneg_left h3 hz,hz]

theorem start_sine (hf : Forced f) (ha : Center f a) (hr : f a ≤ 0.22)
    (hd : 0 ≤ d) (hd' : d ≤ reach) : 0.326*min d 0.25 ≤ deriv f (a+d) := by
  have h0 := (hf.cosine ha.2 (by norm_num : (1:ℝ)^2=1) hd hd').2
  rw [one_mul,one_mul] at h0
  let v := min d 0.25
  have hv : 0 ≤ v := le_min hd (by norm_num)
  have hs : 0 ≤ freq*v := mul_nonneg freq_pos.le hv
  have h1 : freq*v ≤ 0.41 := by
    have ht : v ≤ 0.25 := min_le_right _ _
    linarith only [freq_limits.2,mul_le_mul_of_nonneg_left ht freq_pos.le]
  have h2 : freq*d ≤ π/2 := (mul_le_mul_of_nonneg_left hd' freq_pos.le).trans_eq reach_eq
  have h3 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hs,Real.pi_pos] : -(π/2) ≤ freq*v) h2
    (mul_le_mul_of_nonneg_left (min_le_left d 0.25) freq_pos.le)
  have h4 : 0.13*freq ≤ freq*(0.35-f a) := by
    linarith only [mul_le_mul_of_nonneg_left hr freq_pos.le]
  have h5 := mul_le_mul h4 ((small_support hs h1).trans h3)
    (show 0 ≤ 0.96*(freq*v) by positivity) (by linarith only [h4,freq_pos])
  change 0.326*v ≤ _
  linarith only [h0,h5,hv,congrArg (fun w : ℝ => w*v) freq_sq]

theorem start_displacement (hf : Forced f) (ha : Center f a) (hr : f a ≤ 0.22)
    (ho : Opt 0.04 f (a+x) (a+d)) (hd : 0 ≤ d) (hd' : d ≤ reach) (hx : x ≤ 1.21) :
    d ≤ 0.20*x := by
  have h1 := start_sine hf ha hr hd hd'
  have h2 := Wits.stationary ho (hf.diff _).hasDerivAt
  rcases le_total d 0.25 with h|h
  · rw [min_eq_left h] at h1
    linarith only [hd,h1,h2]
  rw [min_eq_right h] at h1
  linarith only [h1,h2,hx,h]

end Wits.Gaussian.Local.Low
