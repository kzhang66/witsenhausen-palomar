/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRight
public import WitsBenchmark.PracCost_M
public import WitsBenchmark.PracODE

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

def front (h : ℝ → ℝ) := ∫ z in Ioi 0, h z ^ 2 ∂noise

theorem front_split (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (u : ℝ) :
    R h u = front (turn h u (-1)) + front (turn h u 1) := by
  have hi := (reflection (f := fun z => (u-h (u+z))^2) (by fun_prop) (R_integrable hc hb hg u)).2
  simpa only [R,front,turn,one_mul,neg_one_mul,neg_sq,sub_sq_comm u] using! hi

theorem front_line {F : ℝ → ℝ} (hr : 0 < r) (s d z : ℝ) :
    2*s*d*(Ioi 0).indicator F z - s^2*(F z^2/φ 0 z) - s^2/r*(F z^2/φ d z) ≤
    (Ioi 0).indicator (fun z => h z^2) z * TableBound.bell z + r*((d-h z)^2*φ d z) := by
  have he := phi_pos d z
  have he' := phi_pos 0 z
  by_cases hz : 0 < z
  · rw [indicator_of_mem (mem_Ioi.mpr hz),indicator_of_mem (mem_Ioi.mpr hz)]
    have h1 := weighted_square (by norm_num : (0:ℝ)<1) he' (F z) s (h z)
    have h2 := weighted_square hr he (F z) s (d-h z)
    change 2*s*h z*F z-s^2/1*(F z^2/φ 0 z) ≤ 1*(h z^2*TableBound.bell z) at h1
    linarith only [h1,h2]
  rw [indicator_of_notMem (mt mem_Ioi.mp hz),indicator_of_notMem (mt mem_Ioi.mp hz),
    mul_zero,zero_mul]
  have h2 : 0 ≤ s^2*(F z^2/φ 0 z) := by positivity
  have h3 : 0 ≤ s^2/r*(F z^2/φ d z) := by positivity
  have h4 : 0 ≤ r*((d-h z)^2*φ d z) := by positivity
  linarith only [h2,h3,h4]

theorem front_pair (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hr : 0 < r) (hk : 0 < 2*k-1) (m s d : ℝ) :
    2*s*d*(∫ z, (Ioi 0).indicator (flux k m) z) - s^2*(∫ z, flux k m z^2/φ 0 z)
      - s^2/r*(∫ z, flux k m z^2/φ d z) ≤ front h+r*R h d := by
  have hi : Integrable (fun z => h z^2) noise := by simpa using! R_integrable hc hb hg 0
  have h1 := ((flux_mass (by linarith : 0 < k) m).1.indicator
    (measurableSet_Ioi (a := 0))).const_mul (2*s*d)
  have h2 := (squared_mass hk 0 m).1.const_mul (s^2)
  have h3 := (squared_mass hk d m).1.const_mul (s^2/r)
  have h4 := (Resolution.unit_pdf _).1.mp (hi.indicator (measurableSet_Ioi (a := 0)))
  have h5 := translated_int d hc.measurable (R_integrable hc hb hg d)
  rw [front,← integral_indicator measurableSet_Ioi,(Resolution.unit_pdf _).2,
    translated d hc.measurable,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_sub h1 h2]
  erw [← integral_sub (h1.sub h2) h3,← integral_add h4 (h5.const_mul _)]
  exact integral_mono ((h1.sub h2).sub h3) (h4.add (h5.const_mul _))
    (fun z => front_line hr s d z)

end Wits.Gaussian.Local.Low
