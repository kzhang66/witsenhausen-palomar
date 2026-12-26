/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCatData
public import WitsBenchmark.PracCut088_M
public import WitsBenchmark.PracCut0104_M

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

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

theorem every_cut {s : ℕ} (hs : 88 ≤ s) (ht : s ≤ 116) :
    required s ≤ cents (s+1) := by
  interval_cases s
  · exact proof88
  · exact proof89
  · exact proof90
  · exact proof91
  · exact proof92
  · exact proof93
  · exact proof94
  · exact proof95
  · exact proof96
  · exact proof97
  · exact proof98
  · exact proof99
  · exact proof100
  · exact proof101
  · exact proof102
  · exact proof103
  · exact proof104
  · exact proof105
  · exact proof106
  · exact proof107
  · exact proof108
  · exact proof109
  · exact proof110
  · exact proof111
  · exact proof112
  · exact proof113
  · exact proof114
  · exact proof115
  · exact proof116

theorem reject_only {s j : ℕ} (hs : 88 ≤ s) (ht : s ≤ 200)
    (hm : 32 ≤ j) (hx : 1000000*j < cutoff s) (hg : 3.55 ≤ g)
    (he : g ≤ gap (s+1)) : (j:ℝ)/100 < binaryBox g := by
  have hr : s ≤ 116 := by
    by_contra! hn
    have := safe_tail hn ht
    omega
  have hu : j ≤ required s := by unfold required;omega
  have hv : (j:ℝ) ≤ cents (s+1) := by exact_mod_cast hu.trans (every_cut hs hr)
  exact lt_of_le_of_lt ((div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 100)).trans
    (kernel_bound (by omega))) (segment_strict hg he)

end Wits.Gaussian.Local.Cutoff
