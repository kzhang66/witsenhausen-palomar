/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketSplit

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

theorem at30000 : 0.38208 ≤ TableBound.Q 0.3 := by
  have ht : 382080000000000 ≤ lowerQ 30000 := by decide +kernel
  have hh := ((Int.cast_le (R:=ℝ)).mpr ht).trans (Q_box _).1
  rw [show val 30000=0.3 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at130000 : TableBound.Q 1.3 ≤ 0.09681 := by
  have ht : upperQ 130000 ≤ 96810000000000 := by decide +kernel
  have hh := (Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show val 130000=1.3 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at123000 : TableBound.Q 1.23 ≤ 0.10935 := by
  have ht : upperQ 123000 ≤ 109350000000000 := by decide +kernel
  have hh := (Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show val 123000=1.23 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at178000 : 0.03753 ≤ TableBound.Q 1.78 := by
  have ht : 37530000000000 ≤ lowerQ 178000 := by decide +kernel
  have hh := ((Int.cast_le (R:=ℝ)).mpr ht).trans (Q_box _).1
  rw [show val 178000=1.78 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

theorem at271000 : TableBound.Q 2.71 ≤ 0.00337 := by
  have ht : upperQ 271000 ≤ 3370000000000 := by decide +kernel
  have hh := (Q_box _).2.trans ((Int.cast_le (R:=ℝ)).mpr ht)
  rw [show val 271000=2.71 by norm_num [val,TableBound.unit]] at hh
  norm_num [TableBound.P,prec] at hh
  linarith only [hh]

end Wits.Gaussian.Local.Scatter.Narrow
