/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedRamp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Marked
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Sites
variable {u c s : ℝ} {p : Parameters}

variable {i : ℤ} {C : ℝ → ℝ} {A B : ℝ}

def ExcludeLeft (C : ℝ → ℝ) (a z : ℝ) (i : ℤ) (A B : ℝ) :=
  PairPrices C a z i A B ∧
  ∀ t ∈ Ico (0:ℝ) 1, steps a z t ≤ i → goal ≤ C t

def ExcludeRight (C : ℝ → ℝ) (a z : ℝ) (i : ℤ) (A B : ℝ) :=
  PairPrices C a z i A B ∧
  ∀ t ∈ Ico (0:ℝ) 1, i+1 ≤ steps a z t → goal ≤ C t

theorem lower_from_mark (hc : Budget C) (hp : ExcludeLeft C a z i A B)
    (hr : r ≤ site (i+1)) (hm : B ≤ A) (hg : goal ≤ ramp i A B r) : r < z-a := by
  by_contra! h
  rcases le_total (z-a) (site i) with h1|h1
  · exact hc.no_flat fun t ht => hp.2 t ht (rounded_high h1 t)
  have h2 := hc.ramp h1 (h.trans hr) hp.1
  have h3 := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (by norm_num : (0:ℝ) ≤ 25))
    (sub_nonneg.mpr h)
  unfold ramp at hg h2
  linarith only [hg,h2,h3]

theorem upper_from_mark (hc : Budget C) (hp : ExcludeRight C a z i A B)
    (hr : site i ≤ r) (hm : A ≤ B) (hg : goal ≤ ramp i A B r) : z-a < r := by
  by_contra! h
  rcases le_total (site (i+1)) (z-a) with h1|h1
  · exact hc.no_flat fun t ht => hp.2 t ht (rounded_low h1 t)
  have h2 := hc.ramp (hr.trans h) h1 hp.1
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hm) (by norm_num : (0:ℝ) ≤ 25))
    (sub_nonneg.mpr h)
  unfold ramp at hg h2
  linarith only [hg,h2,h3]

end Wits.Gaussian.Local.Marked
