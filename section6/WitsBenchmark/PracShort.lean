/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBridge_M
public import WitsBenchmark.PracMiddle
public import WitsBenchmark.PracFar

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

theorem short_range_impossible (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (ha : Center (R h) a) (ha' : R h a < 0.16) (he : |e|=1)
    (hl : 1.1 ≤ d) (hu : d ≤ 3.2) :
    0.16+0.04*d*(8.4-d) < R h (a+e*d) := by
  obtain ⟨hv,hb',hg'⟩ := turn_growth hc hb hg he a
  have hh : R (turn h a e) 0 < 0.16 := by rw [turn_risk hc he,mul_zero,add_zero];exact ha'
  have hz : Center (R (turn h a e)) 0 :=
    ⟨hh.trans (by norm_num),turn_score hc hb hg he ha.2⟩
  rw [← turn_risk hc he]
  rcases le_total d 1.6 with h1|h1
  · exact middle_exclusion hv hb' hg' hz hh hl h1
  exact far_exclusion hv hb' hg' hh h1 hu

theorem short_general (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (ha' : R h a < 0.16)
    (he : |e|=1) (hd : 0 ≤ d) (hu : d ≤ 3.2)
    (hr : R h (a+e*d) ≤ 0.16+0.04*d*(8.4-d))
    (hg' : d ≤ 1.1 → 0.35 ≤ R h (a+e*d) → e*deriv (R h) (a+e*d) ≤ 0.08*(4.2-d)) :
    a+e*d ∈ basin (R h) a ∧ d < 0.972 := by
  have hl : d < 1.1 :=
    lt_of_not_ge (fun h1 => (not_lt.mpr hr) (short_range_impossible hc hb hg ha ha' he h1 hu))
  have hf := forced hc hm hb hg
  have he' : e^2=1 := by rw [← sq_abs,he,one_pow]
  have hs := hf.turn a he'
  have hh : path (R h) a e 0 < 0.16 := by simpa [path] using ha'
  have hm' : R h (a+e*d) < 0.35 := short_exclusion (f := path (R h) a e) (d := d) hs hh hd hl.le hr (by
    rw [path_deriv hf.diff]
    exact hg' hl.le)
  have hdist : |a+e*d-a| = d := by
    rw [show a+e*d-a = e*d by ring,abs_mul,he,one_mul,abs_of_nonneg hd]
  have hx := hf.close ha.1 hm' (by rw [hdist];linarith [reach_bounds.1])
  exact ⟨hx,hdist ▸ ((hf.radius ha hx).trans reach_bounds.2)⟩

theorem lemma_S3_3 (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (ha' : R (p.fit T) a < 0.16)
    (he : |e|=1) (hd : 0 ≤ d) (hu : d ≤ 3.2)
    (hr : R (p.fit T) (a+e*d) ≤ 0.16+0.04*d*(8.4-d))
    (hg : d ≤ 1.1 → 0.35 ≤ R (p.fit T) (a+e*d) →
      e*deriv (R (p.fit T)) (a+e*d) ≤ 0.08*(4.2-d)) :
    a+e*d ∈ basin (R (p.fit T)) a ∧ d < 0.972 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact short_general (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha ha' he hd hu hr hg

end Wits.Gaussian.Local.Low
