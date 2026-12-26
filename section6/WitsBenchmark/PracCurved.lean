/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracBendNear
public import WitsBenchmark.PracBendMid
public import WitsBenchmark.PracBendLong
public import WitsBenchmark.PracSlope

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

theorem uniform_bend (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hl : 0 ≤ d) (hu : d ≤ 0.52) (hr : R h (-d) < 0.16)
    (hs : deriv (R h) 0 ≤ 0.08*(4.15-d)) :
    0.203 < deriv (deriv (R h)) 0/2 := by
  rcases le_total d 0.32 with h1|h1
  · exact probeNear_bend hc hb hg hl h1 hr hs
  rcases le_total d 0.43 with h2|h2
  · exact probeMid_bend hc hb hg h1 h2 hr hs
  exact probeLong_bend hc hb hg h2 hu hr hs

theorem shape_bound (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (he : |e|=1) (hd : 0 ≤ d) (hu : a+e*d ∈ basin (R h) a)
    (hs : e*deriv (R h) (a+e*d) ≤ 0.08*(4.15-d)) :
    d < 0.52 ∧ 0.203 < deriv (deriv (R h)) (a+e*d)/2 := by
  have hf := forced hc hm hb hg
  have h1 := move_tight hc hm hb hg ha hr he hu hs
  obtain ⟨hc',hb',hg'⟩ := turn_growth hc hb hg he (a+e*d)
  obtain ⟨h2,h3⟩ := turn_jets hf hc he (a+e*d) 0
  rw [mul_zero,add_zero] at h2 h3
  refine ⟨h1,?_⟩
  rw [← h3]
  exact uniform_bend hc' hb' hg' hd h1.le
    (by rwa [turn_risk hc he,show a+e*d+e*(-d)=a by ring]) (by rwa [h2])

theorem shape_on_branch (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (he : |e|=1) (hs : s ∈ Icc (0:ℝ) 4.15)
    (ho : Opt 0.04 (R h) (a+e*s) (a+e*d)) (hu : a+e*d ∈ basin (R h) a) :
    0 ≤ d ∧ d ≤ gamma s ∧ d < 0.52 ∧ 0.203 < deriv (deriv (R h)) (a+e*d)/2 := by
  obtain ⟨hd,hst,hbnd,_⟩ := move_bound hc hm hb hg ha hr he ⟨hs.1,by linarith [hs.2]⟩ ho hu
  exact ⟨hd,hbnd,shape_bound hc hm hb hg ha hr he hd hu (by linarith [hs.2])⟩

theorem lemma_S3_5 (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a < 0.16)
    (he : |e|=1) (hs : s ∈ Icc (0:ℝ) 4.15)
    (ho : Opt 0.04 (R (p.fit T)) (a+e*s) (a+e*d))
    (hu : a+e*d ∈ basin (R (p.fit T)) a) :
    0 ≤ d ∧ d ≤ gamma s ∧ d < 0.52 ∧ 0.203 < deriv (deriv (R (p.fit T))) (a+e*d)/2 := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  exact shape_on_branch (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha hr he hs ho hu

end Wits.Gaussian.Local.Low
