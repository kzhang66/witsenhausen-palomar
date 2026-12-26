/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracLegCertificate
public import WitsBenchmark.PracRoundingCost

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {s i j : ℕ}

def blend (s i : ℕ) (w k : ℝ) :=
  k*((1-w)*((gridInt s i:ℝ)/10^8)+w*((gridInt s (i+1):ℝ)/10^8))

theorem fit_knots (hg : knot0 g = gap s) : g ∈ Icc (gap s) (gap (s+1)) := by
  obtain ⟨hw,he⟩ := between_knots g
  rw [step_up,← hg]
  exact ⟨by linarith only [hw.1,he],by linarith only [hw.2,he]⟩

structure PriceCertificate (g m n : ℝ) (F : ℝ → ℝ) (s i j : ℕ) (w x v y : ℝ) : Prop where
  lo : 88 ≤ s
  hi : s+1 ≤ 200
  step : knot0 g = gap s
  first : VertexMix m n i w x
  second : VertexMix m n j v y
  down : F (gap s) ≤ blend s i w x
  up : F (gap (s+1)) ≤ blend (s+1) j v y

theorem integer_risk (hg : 4.6 ≤ g) (F : ℝ → ℝ) (hc : Continuous h)
    (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hp : PriceCertificate g m n F s i j w x v y) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤ m*rightPart h z+n*leftPart h (z+g) := by
  have ht := grid_supports hp.lo hp.hi (fit_knots hp.step) hp.first hp.second
  have h1 := hp.down.trans (line_sum hp.first.1 hp.first.2.1.le s i)
  have h2 := hp.up.trans (line_sum hp.second.1 hp.second.2.1.le (s+1) j)
  rw [step_up,← hp.step] at ht
  rw [← hp.step] at h1
  rw [step_up,← hp.step] at h2
  have hm := hp.first.2.1.le.trans hp.first.2.2.1
  have hn := hp.first.2.2.2.1.le.trans hp.first.2.2.2.2
  exact gap_average hc hD hh hg hm hn ht F h1 h2 z


end Wits.Gaussian.Local.Table
