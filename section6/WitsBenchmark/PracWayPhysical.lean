/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracWayEnvelope
public import WitsBenchmark.PracBoundDone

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

def Reaches (f : ℝ → ℝ) (a : ℝ) :=
  ∃ w, Opt 0.04 f (a+4.55) w ∧ w-a < 0.9

theorem known_signals (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (hl : r ≤ a-2.5) (hw : a-T r ≤ 0.46) (hx : Reaches (R (p.fit T)) a) :
    FarSignals T a := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hm := mono_choice (by norm_num : (0:ℝ)<0.04) ho
  have hc : T a = a := wins_every (post_cont _) (post_mono _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv ha (ho a)
  refine ⟨fun s hs => (hm (show a+s ≤ a by linarith)).trans hc.le,?_,?_⟩
  · intro s hs
    have h1 := hm (show r ≤ a+s by linarith only [hs.1,hl])
    linarith only [hw,h1]
  intro s hs
  obtain ⟨w,h1,h2⟩ := hx
  have h3 := ordered (by norm_num : (0:ℝ)<0.04)
    (show a+s < a+4.55 by linarith only [hs.2]) (ho _) h1
  have hb := Probe.three_rectangles ht ha hr (L:=4.55) (Or.inl ⟨rfl,rfl⟩)
  rw [show (0.2:ℝ) = 0.20 by norm_num]
  exact (hb.2.1 s ⟨hs.1.le,hs.2.le⟩ _ (ho _) (by linarith only [h2,h3])).1

end Wits.Gaussian.Local.Low
