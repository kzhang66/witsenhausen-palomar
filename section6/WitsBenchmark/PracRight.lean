/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCaps
public import WitsBenchmark.PracAccount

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

theorem weighted_pair (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hr : 0 < r) (s d : ℝ) :
    2*s*d*(∫ z, (Ioi 0).indicator signal z) - s^2*(∫ z, charged z)
      - s^2/r*(∫ z, signal z^2/φ d z) ≤ rightPart h 0+r*R h d := by
  have h1 := (signal_int.indicator (measurableSet_Ioi (a := 0))).const_mul (2*s*d)
  have h2 := charged_int.1.const_mul (s^2)
  have h3 := (squared_mass (by norm_num : (0:ℝ)<2*4.7-1) d 3.067).1.const_mul (s^2/r)
  have h4 := (Resolution.unit_pdf _).1.mp
    ((account_int hc hb hg 0).indicator (measurableSet_Ioi (a := 0)))
  have h5 := translated_int d hc.measurable (R_integrable hc hb hg d)
  rw [rightPart,← integral_indicator measurableSet_Ioi,(Resolution.unit_pdf _).2,
    translated d hc.measurable,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_sub h1 h2]
  erw [← integral_sub (h1.sub h2) h3,← integral_add h4 (h5.const_mul _)]
  exact integral_mono ((h1.sub h2).sub h3) (h4.add (h5.const_mul _))
    (fun z => pair_line hr s d z)

theorem weighted_right (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hl : 4 ≤ d) (hu : d ≤ 5.2) :
    0.0146+0.046*0.45 ≤ rightPart h 0+0.046*R h d := by
  refine le_trans ?_ (weighted_pair hc hb hg (by norm_num : (0:ℝ)<0.046) 0.01475 d)
  have h1 := signal_cost hl hu
  have h2 := mul_le_mul_of_nonneg_left signal_area (by linarith : 0 ≤ d)
  have h3 := charged_int.2
  norm_num at h1 h2 h3 hl hu ⊢
  linarith only [h1,h2,h3,hl,hu]

end Wits.Gaussian.Local.Low
