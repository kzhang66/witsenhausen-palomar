/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChainType

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Chain
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table Route Marked Location Cutoff
variable {p : Parameters} {u v : Vertex} {P : Program} {S : Finset ℝ} {V : ℝ → Vertex}

variable {L U : Option ℝ} {s r : State}

theorem wide_mixed (hu : 4 < |z-a|) (haz : a < z) (t : ℝ) :
    100 ≤ index z t-index a t := by
  rw [abs_of_pos (sub_pos.mpr haz)] at hu
  apply adjacent_floor
  norm_num [site];linarith

theorem fits_pair (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (haz : a < z) (hl : Street h a L (some z)) (hr : Street h z (some a) U)
    (ht : t ∈ Ico (0:ℝ) 1)
    (h1 : Encoded h a L (some z) t s) (h2 : Encoded h z (some a) U t r)
    (hd : index z t-index a t < 200) :
    noCollision (index a t) (index z t) s r := by
  cases s with
  | coarse i =>
    cases r with
    | coarse j => trivial
    | fine j k =>
      have hu := (separation hc hm hb hh hz ha haz.ne).2.1 h2.1
      rw [abs_sub_comm] at hu
      have := wide_mixed hu haz t
      simp only [noCollision]
      omega
  | fine i l =>
    cases r with
    | coarse j =>
      have hu := (separation hc hm hb hh ha hz haz.ne').2.1 h1.1
      have := wide_mixed hu haz t
      simp only [noCollision]
      omega
    | fine j k =>
      obtain ⟨l',r',he,⟨_,h3⟩,⟨_,h4⟩⟩ := build_edge hc hm hb hh ha hz haz h1.1 h2.1 hl hr ht
      have h5 := (distinct_count h3 h1.2).2
      have h6 := (distinct_count h4 h2.2).1
      rw [h5,h6] at he
      exact no_false_drop he hd

end Wits.Gaussian.Local.Chain
