/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFront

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

theorem half_mass (hl : 3.2 ≤ d) :
    0.991*(sqrt 3.5)⁻¹ ≤ ∫ y, (Ioi 0).indicator (flux 3.5 (0.46*d)) y := by
  have hs : 1.8 ≤ sqrt 3.5 := by apply Real.le_sqrt_of_sq_le;norm_num
  have hp : (0:ℝ) < 3.5 := by norm_num
  have h := cut_bound hp
    (by nlinarith : 2.4 ≤ sqrt 3.5 * (0.46*d-0)) guardQ3
  let F := flux 3.5 (0.46*d)
  have he : ((Iic 0).indicator F)+(Ioi 0).indicator F = F := by
    ext y
    by_cases hy : 0 < y
    · simp [hy,not_le.mpr hy]
    simp [hy,le_of_not_gt hy]
  obtain ⟨hf,hm⟩ := flux_mass hp (0.46*d)
  have hi := integral_add (hf.indicator (measurableSet_Iic (a := 0)))
    (hf.indicator (measurableSet_Ioi (a := 0)))
  change (∫ y, (((Iic 0).indicator F)+(Ioi 0).indicator F) y) = _ at hi
  rw [he,show (∫ y, F y) = (sqrt 3.5)⁻¹ from hm] at hi
  linarith only [hi,h]

theorem half_edges (hl : 3.2 ≤ d) (hu : d ≤ 4.022) :
    bill 3.5 2.4 0.54 (0.41+2.4*0.16) (d^2) < d^2 * (0.991^2*sqrt (2*3.5-1)) := by
  have hx : (2.4494:ℝ) ≤ sqrt (2*3.5-1) := by apply Real.le_sqrt_of_sq_le;norm_num
  have h1 : EdgeOK 3.5 2.4 0.54 (0.41+2.4*0.16) (0.991^2*2.4494) (3.2^2) := by
    apply edge_cert <;> norm_num [ex]
  have h2 : EdgeOK 3.5 2.4 0.54 (0.41+2.4*0.16) (0.991^2*2.4494) (4.022^2) := by
    apply edge_cert <;> norm_num [ex]
  exact lt_of_lt_of_le (interval_bill (by norm_num) (by norm_num) (by norm_num)
    h1 h2 (by nlinarith) (by nlinarith)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) (sq_nonneg _))

end Wits.Gaussian.Local.Low
