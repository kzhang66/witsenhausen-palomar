/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarLast_M
public import WitsBenchmark.PracWayLower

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

open Central
def topField (y : ℝ) :=
  (0.2/(1-0.2*y)^2+0.0071*((y+0.607)*exp (y^2/2)))*
    exp (0.46*y+0.46^2/2)/10

theorem far_estimate (hs : p.σ=5) (hy : 0 ≤ y) (hu : y ≤ 3.5) :
    upperFar p y ≤ topField y := by
  have hd : 0 < dens p 25 := by
    rw [Numbers.source_density hs]
    have := norm_pos
    positivity
  have h0 := rightQ_pos p 25
  have h1 := rightQ_drop p
  have h2 : 0 < beforePart y := Real.exp_pos _
  have h3 : 0 ≤ lastPart y := by unfold lastPart; positivity
  have h4 : 0 ≤ 0.2/(1-0.2*y)^2+0.0071*lastPart y := by
    have : 0 < 1-0.2*y := by linarith only [hu]
    positivity
  have he : topField y =
      (0.2/(1-0.2*y)^2+0.0071*lastPart y)/(10*beforePart y) := by
    unfold topField lastPart beforePart
    rw [show -0.46*y-0.46^2/2= -(0.46*y+0.46^2/2) by ring,Real.exp_neg]
    field_simp
  rw [upperFar,he,div_sub_one h0.ne',div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ h0
  have h5 := mul_le_mul_of_nonneg_left (last_mass hs) h3
  have h6 := first_mean_mass hs hy hu
  have h7 := mul_le_mul_of_nonneg_left (mass_floor hs) h4
  have h8 : (rightQ p 25*outMean p y + lastPart y*rightQ p 29.55)*10 ≤
      (0.2/(1-0.2*y)^2+0.0071*lastPart y)*(rightQ p 22.5-rightQ p 25) := by
    linarith only [h5,h6,h7]
  convert mul_le_mul_of_nonneg_right h8 h2.le using 1 <;> field_simp <;> ring

end Wits.Gaussian.Local.Low
