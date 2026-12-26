/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracUncutGap

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Location
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Marked
variable {C : ℝ → ℝ} {S : Finset ℝ}
def Apart (f : ℝ → ℝ) := ∀ a z, Center f a → Center f z → a < z →
  f a < 0.16 → f z < 0.16 → 4.60 < z-a

def FourRanges (f : ℝ → ℝ) (a z : ℝ) :=
  (a ∈ Ioc (4:ℝ) 5.20 → 6.134 < z-a) ∧
  (a ∈ Ioc (5.20:ℝ) 6.52 → 5.80 < z-a) ∧
  (a ∈ Ioc (6.52:ℝ) 8 → 5.60 < z-a) ∧
  (a ∈ Ioo (8:ℝ) 11.222 → (f z < 0.16 ∨ ∃ u, a+4.60 < u ∧ u < z) → 4.60 < z-a)

theorem four_ranges (hd : PriceData S f C) (hS : CompleteCenters S f)
    (hp : Neighbors f a z) (hs : Apart f) : FourRanges f a z := by
  have he := hp.2.2.1
  have hg (h1 : 4 < a) (h2 : a ≤ 11.222) : f a < 0.16 :=
    (actual_limits hd hS hp.1).1 (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hh (h1 : 4 < a) (h2 : a ≤ 8) :
      (a ∈ Icc (5.20:ℝ) 6.52 → 5.80 < z-a) ∧
      (a ∈ Icc (6.52:ℝ) 8 → 5.60 < z-a) := by
    rcases le_or_gt z 24 with hz|hz
    · have hv := pair_retained hS hp (abs_le.mpr ⟨by linarith,by linarith⟩)
        (abs_le.mpr ⟨by linarith,hz⟩)
      exact outer_rows hd.budget (hd.outside _ _ hv (hg h1 (by linarith)))
    exact ⟨fun _ => by linarith,fun _ => by linarith⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    exact (actual_wide hd hS hp ⟨h.2,by linarith only [h.1,he]⟩).2.2.1
  · intro h
    exact (hh (by linarith only [h.1]) (by linarith only [h.2])).1 ⟨h.1.le,h.2⟩
  · intro h
    exact (hh (by linarith only [h.1]) h.2).2 ⟨h.1.le,h.2⟩
  intro h h0
  rcases h0 with h0|⟨u,h1,h2⟩
  · exact hs _ _ hp.1 hp.2.1 he (hg (by linarith only [h.1]) h.2.le) h0
  linarith only [h1,h2]

end Wits.Gaussian.Local.Location
