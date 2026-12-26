/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMarkedNumbers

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

variable {W : Band} {C : ℝ → ℝ}

def typeGG (f : ℝ → ℝ) (a z : ℝ) := f a < 0.16 ∧ f z < 0.16

def Meets (a z c : ℝ) := a ≤ c ∧ -c ≤ z
def MarkedCost (W : Band) (f C : ℝ → ℝ) (a z : ℝ) :=
  ∀ t ∈ Ico (0:ℝ) 1, index a t ≤ W.span → -W.span ≤ index z t →
    (typeGG f a z → W.floor (steps a z t) ≤ C t) ∧
    (¬typeGG f a z → (W.other:ℝ) ≤ C t)

theorem exclude_other (hc : Budget C) (hv : Valid W) (ha : Meets a z (site W.span))
    (hp : MarkedCost W f C a z) : typeGG f a z ∧ z-a ∈ Ioo W.lo W.hi := by
  have hh (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :=
    hp t ht (mark_meets ha.1 ha.2 ht).1 (mark_meets ha.1 ha.2 ht).2
  have hg : typeGG f a z := by
    by_contra hn
    exact hc.no_flat fun t ht => hv.non.trans ((hh t ht).2 hn)
  exact ⟨hg,from_band hc hv (fun t ht => (hh t ht).1 hg)⟩

theorem crosses_four (hc : Budget C) (ha : Meets a z 4) (hp : MarkedCost central f C a z) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.193 < z-a ∧ z-a < 7.222 := by
  rw [← show site central.span = 4 by norm_num [site,central]] at ha
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := exclude_other hc central_valid ha hp
  exact ⟨h1,h2,h3,h4⟩

theorem crosses_extended (hc : Budget C) (ha : Meets a z 5.20) (hp : MarkedCost extended f C a z) :
    f a < 0.16 ∧ f z < 0.16 ∧ 6.134 < z-a ∧ z-a < 7.460 := by
  rw [← show site extended.span = 5.20 by norm_num [site,extended]] at ha
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := exclude_other hc extended_valid ha hp
  exact ⟨h1,h2,h3,h4⟩

theorem crosses_origin (hc : Budget C) (ha : a ≤ 0) (hz : 0 ≤ z)
    (hp : MarkedCost originBand f C a z) : 6.259 < z-a ∧ z-a < 6.859 := by
  have hh : Meets a z (site originBand.span) := by
    rw [show site originBand.span = 0 by norm_num [site,originBand]]
    exact ⟨ha,by simpa using hz⟩
  exact (exclude_other hc origin_valid hh hp).2

theorem no_ray (hc : Budget C) (hv : Valid W)
    (hh : ∀ t ∈ Ico (0:ℝ) 1, (W.other:ℝ) ≤ C t) : False :=
  hc.no_flat fun t ht => hv.non.trans (hh t ht)

end Wits.Gaussian.Local.Marked
