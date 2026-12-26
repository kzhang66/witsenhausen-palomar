/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracLocationTrace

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

open Route Marked
variable {P : Program} {D : Vertex → ℤ} {S : Finset ℝ} {C : ℝ → ℝ}

theorem outside_tests (ht : Tests P D) (hh : Realizes P S f C) (ha : Consecutive S a z)
    (hG : f a < 0.16) : OuterRows C a z := by
  constructor
  · intro t h hi hj hk
    obtain ⟨c,hc,hu⟩ := hh t h
    obtain ⟨u,v,h1,h2,h3⟩ := hc.edge _ _ ha
    have he := ht.short145 u v h3.1 (h1.2.1.mpr hG)
      (hi.trans_eq h1.1.symm) (h1.1.trans_le hj) (by rw [h2.1,h1.1];exact hk)
    have hl := he.trans (lower_edge ht.ref ht.lower h3)
    exact le_trans (by exact_mod_cast hl) hu
  intro t h hi hj hk
  obtain ⟨c,hc,hu⟩ := hh t h
  obtain ⟨u,v,h1,h2,h3⟩ := hc.edge _ _ ha
  have he := ht.short140 u v h3.1 (h1.2.1.mpr hG)
    (hi.trans_eq h1.1.symm) (h1.1.trans_le hj) (by rw [h2.1,h1.1];exact hk)
  have hl := he.trans (lower_edge ht.ref ht.lower h3)
  exact le_trans (by exact_mod_cast hl) hu

theorem price_data (ht : Tests P D) (hh : Realizes P S f C) (hb : Budget C) :
    PriceData S f C := by
  refine ⟨hb,fun _ ha => vertices ht hh ha,?_,fun _ _ ha => pairs ht hh ht.inner ha,
    fun _ _ ha => pairs ht hh ht.wide ha,fun _ _ ha hg => outside_tests ht hh ha hg⟩
  intro t h ho
  obtain ⟨c,hc,hu⟩ := hh t h
  exact le_trans (by exact_mod_cast open_mark ht hc ho) hu

open Parameters


end Wits.Gaussian.Local.Location
