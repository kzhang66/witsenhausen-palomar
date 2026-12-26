/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCut0104_M
public import WitsBenchmark.PracCutBoth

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

set_option maxRecDepth 6000
variable {s : ℕ}

theorem sum_slices (s n : ℕ) : ∑ i ∈ Finset.range n, amount (slice s i) = amount (prefixSum s n) := by
  induction n with
  | zero => simp [prefixSum,amount]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,prefixSum,amount,amount,amount,Nat.cast_add,add_div]

theorem raw_table (hs : s ≤ 117) :
    1/128*rho*gap s^3*amount (prefixSum s 256) ≤
      ∫ t in (-0.5:ℝ)..1.5, Charge.core (gap s) t 1 1 := by
  let F (t : ℝ) := Charge.core (gap s) t 1 1
  have hi (i : ℕ) (_ : i < 256) : IntervalIntegrable F volume (knot i) (knot (i+1)) :=
    (continuous_core one_pos one_pos _).intervalIntegrable _ _
  rw [← sum_slices,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (fun i hi => single hs (Finset.mem_range.mp hi))) ?_
  change (∑ i ∈ Finset.range 256, ∫ t in knot i..knot (i+1), F t) ≤ _
  rw [intervalIntegral.sum_integral_adjacent_intervals hi,show knot 0= -0.5 by norm_num [knot],
    show knot 256=1.5 by norm_num [knot]]

theorem kernel_bound (hs : s ≤ 117) :
    (cents s:ℝ)/100 ≤ ∫ t in (-0.5:ℝ)..1.5, Charge.core (gap s) t 1 1 := by
  apply le_trans _ (raw_table hs)
  have he := (division (100*phiInt*s^3*prefixSum s 256) (128*10^14*25^3*unit)
    (by have := unit_pos;positivity)).1
  refine le_trans (div_le_div_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 100)) (le_of_eq ?_)
  unfold gap rho amount
  push_cast
  ring

theorem safe_short (hc : Continuous h) (hb : 0 ≤ b) (hh : ∀ y, |h y| ≤ 2*|y|+b)
    (hg : 3.55 ≤ z-a) (hs : z-a ≤ gap s) (hj : s ≤ 117) :
    (cents s:ℝ)/100 ≤ R h a + R h z := by
  have hp := risk_compare hc hb hh hg hs a
  rw [add_sub_cancel] at hp
  exact (kernel_bound hj).trans hp

end Wits.Gaussian.Local.Cutoff
