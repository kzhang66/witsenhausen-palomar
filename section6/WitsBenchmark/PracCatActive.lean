/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCatExact

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

open Route
variable {s : ℕ} {v w : State} {L U K V : Option ℝ}

theorem no_drop (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (ha : Encoded h a L U t v) (hz : Encoded h z K V t w)
    (hg : 3.55 ≤ z-a) (he : z-a ≤ gap (s+1)) (hs : 88 ≤ s) (ht : s ≤ 200) :
    cutoff s ≤ 1000000*(limitBin v+limitBin w) := by
  by_contra! h1
  have hm : 32 ≤ limitBin v+limitBin w := by have := boundBin v;have := boundBin w;omega
  have hx := (reject_only hs ht hm h1 hg he).trans_le (extended_cost hc hb hh hg a)
  have h2 := add_lt_add (price_of_type ha) (price_of_type hz)
  rw [Nat.cast_add,add_sub_cancel,add_div] at hx
  exact (lt_asymm h2 hx)

theorem actual_edge (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (h1 : Center (R h) a) (h2 : Center (R h) z) (haz : a < z)
    (ha : Encoded h a L U t v) (hz : Encoded h z K V t w)
    (he : (s:ℤ)=index z t-index a t) (ht : s ≤ 200) :
    88 ≤ s ∧ cutoff s ≤ 1000000*(limitBin v+limitBin w) := by
  have hl := (true_edge hc hm hb hh h1 h2 haz t).1
  have hs : 88 ≤ s := by omega
  have hd := (separation hc hm hb hh h1 h2 haz.ne').1
  rw [abs_of_pos (sub_pos.mpr haz)] at hd
  have hu := (abs_lt.mp (gap_error a z t)).1
  rw [← he,site,Int.cast_natCast] at hu
  exact ⟨hs,no_drop hc hb hh ha hz hd.le (by rw [gap];push_cast;linarith only [hu]) hs ht⟩

end Wits.Gaussian.Local.Cutoff
