/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracJets
public import WitsBenchmark.PracRise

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

theorem early_move (hc : Continuous h) (hb : 0 ≤ B) (hg : ∀ y, |h y| ≤ 2*|y|+B)
    (hf : Forced (R h)) (ha : Center (R h) 0) (hr : R h 0 < 0.16)
    (hu : d ∈ basin (R h) 0) (hs : deriv (R h) d ≤ 0.08*(4.15-d)) :
    d < 0.52 := by
  apply lt_of_not_ge
  intro hl
  have h0 : (0:ℝ) ∈ basin (R h) 0 := mem_connectedComponentIn ha.1
  have hm : (0.52:ℝ) ∈ basin (R h) 0 :=
    isPreconnected_connectedComponentIn.ordConnected.out h0 hu ⟨by norm_num,hl⟩
  linarith only [steep hc hb hg ha.2 hr,(hf.grad 0).monotoneOn hm hu hl,hs,hl]

theorem move_tight (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (he : |e|=1) (hu : a+e*d ∈ basin (R h) a)
    (hs : e*deriv (R h) (a+e*d) ≤ 0.08*(4.15-d)) : d < 0.52 := by
  have hf := forced hc hm hb hg
  obtain ⟨hc',hb',hg'⟩ := turn_growth hc hb hg he a
  obtain ⟨hf',ha',hu'⟩ := turn_component hc hf ha he hu
  exact early_move hc' hb' hg' hf' ha' (by rwa [turn_risk hc he,mul_zero,add_zero]) hu'
    (by rwa [(turn_jets hf hc he _ _).1])

end Wits.Gaussian.Local.Low
