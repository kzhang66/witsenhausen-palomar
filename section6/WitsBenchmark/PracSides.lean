/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRight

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

theorem opposite (hc : Continuous h) (a : ℝ) :
    rightPart (turn h a (-1)) 0 = leftPart h a := by
  have hm : Measurable (account h a) := ladder_meas.mul
    (show Continuous (fun z => (h (a+z)-a)^2) by fun_prop).measurable
  rw [rightPart,leftPart,← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Iio]
  refine Eq.trans ?_ (Remote.reflect_int 1
    (hm.indicator (measurableSet_Iio (a := (0:ℝ)))))
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : 0 < z
  · simp [account,turn,hz,ladder,neg_sq,sub_sq_comm a (h (a + -z))]
  simp [hz]

theorem guard_both (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (a : ℝ) (hl : 4 ≤ d) (hu : d ≤ 5.2) :
    0.0146+0.046*0.45 ≤ rightPart h a+0.046*R h (a+d) ∧
    0.0146+0.046*0.45 ≤ leftPart h a+0.046*R h (a-d) := by
  have hh (e : ℝ) (he : |e| = 1) :
      0.0146+0.046*0.45 ≤ rightPart (turn h a e) 0+0.046*R h (a+e*d) := by
    obtain ⟨hv,hb',hg'⟩ := turn_growth hc hb hg he a
    rw [← turn_risk hc he]
    exact weighted_right hv hb' hg' hl hu
  have hp := hh 1 (by norm_num)
  have hn := hh (-1) (by norm_num)
  rw [opposite hc,neg_one_mul,← sub_eq_add_neg] at hn
  refine ⟨?_,hn⟩
  simpa [rightPart,account,turn] using hp

theorem guard (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B) (a : ℝ) :
    (rightPart h a < 0.0145 → ∀ u ∈ Icc (a+4) (a+5.2), 0.45 ≤ R h u) ∧
    (leftPart h a < 0.0145 → ∀ u ∈ Icc (a-5.2) (a-4), 0.45 ≤ R h u) := by
  constructor
  · rintro h0 u ⟨h1,h2⟩
    have hi := (guard_both (d := u-a) hc hb hg a (by linarith) (by linarith)).1
    rw [add_sub_cancel] at hi
    linarith only [h0,hi]
  rintro h0 u ⟨h1,h2⟩
  have hi := (guard_both (d := a-u) hc hb hg a (by linarith) (by linarith)).2
  rw [sub_sub_cancel] at hi
  linarith only [h0,hi]

end Wits.Gaussian.Local.Low
