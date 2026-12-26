/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14RayCache

@[expose] public section

namespace Wits.Gaussian.V14.RayProof.Midpoint.Compact
set_option maxRecDepth 80000
set_option maxHeartbeats 30000000
set_option Elab.async false
theorem checked00 : blockCheck 0 = true := by decide +kernel
theorem checked01 : blockCheck 1 = true := by decide +kernel
theorem checked02 : blockCheck 2 = true := by decide +kernel
theorem checked03 : blockCheck 3 = true := by decide +kernel
theorem checked04 : blockCheck 4 = true := by decide +kernel
theorem checked05 : blockCheck 5 = true := by decide +kernel
theorem checked06 : blockCheck 6 = true := by decide +kernel
theorem checked07 : blockCheck 7 = true := by decide +kernel
theorem checked08 : blockCheck 8 = true := by decide +kernel
theorem checked09 : blockCheck 9 = true := by decide +kernel
theorem checked10 : blockCheck 10 = true := by decide +kernel
theorem checked11 : blockCheck 11 = true := by decide +kernel
theorem checked12 : blockCheck 12 = true := by decide +kernel
theorem checked13 : blockCheck 13 = true := by decide +kernel
theorem checked14 : blockCheck 14 = true := by decide +kernel
theorem checked15 : blockCheck 15 = true := by decide +kernel
theorem checked16 : blockCheck 16 = true := by decide +kernel
theorem checked17 : blockCheck 17 = true := by decide +kernel
theorem checked18 : blockCheck 18 = true := by decide +kernel
theorem checked19 : blockCheck 19 = true := by decide +kernel
theorem checked20 : blockCheck 20 = true := by decide +kernel
theorem checked21 : blockCheck 21 = true := by decide +kernel
theorem checked22 : blockCheck 22 = true := by decide +kernel
theorem checked23 : blockCheck 23 = true := by decide +kernel
theorem checked24 : blockCheck 24 = true := by decide +kernel
theorem checked25 : blockCheck 25 = true := by decide +kernel
theorem checked26 : blockCheck 26 = true := by decide +kernel
theorem checked27 : blockCheck 27 = true := by decide +kernel
theorem checked28 : blockCheck 28 = true := by decide +kernel
theorem checked29 : blockCheck 29 = true := by decide +kernel
theorem checked30 : blockCheck 30 = true := by decide +kernel
theorem checked31 : blockCheck 31 = true := by decide +kernel
theorem checked32 : blockCheck 32 = true := by decide +kernel
theorem checked33 : blockCheck 33 = true := by decide +kernel
theorem checked34 : blockCheck 34 = true := by decide +kernel
theorem checked35 : blockCheck 35 = true := by decide +kernel
theorem checked36 : blockCheck 36 = true := by decide +kernel
theorem checked37 : blockCheck 37 = true := by decide +kernel
theorem checked38 : blockCheck 38 = true := by decide +kernel
theorem checked39 : blockCheck 39 = true := by decide +kernel
theorem checked40 : blockCheck 40 = true := by decide +kernel
theorem checked41 : blockCheck 41 = true := by decide +kernel
theorem checked42 : blockCheck 42 = true := by decide +kernel
theorem checked43 : blockCheck 43 = true := by decide +kernel
theorem checked44 : blockCheck 44 = true := by decide +kernel
theorem checked45 : blockCheck 45 = true := by decide +kernel
theorem checked46 : blockCheck 46 = true := by decide +kernel
theorem checked47 : blockCheck 47 = true := by decide +kernel
theorem checked48 : blockCheck 48 = true := by decide +kernel
theorem checked49 : blockCheck 49 = true := by decide +kernel
theorem allChecked (k : ℕ) (hk : k < 50) : blockCheck k = true := by
  match k with
  | 0 => exact checked00
  | 1 => exact checked01
  | 2 => exact checked02
  | 3 => exact checked03
  | 4 => exact checked04
  | 5 => exact checked05
  | 6 => exact checked06
  | 7 => exact checked07
  | 8 => exact checked08
  | 9 => exact checked09
  | 10 => exact checked10
  | 11 => exact checked11
  | 12 => exact checked12
  | 13 => exact checked13
  | 14 => exact checked14
  | 15 => exact checked15
  | 16 => exact checked16
  | 17 => exact checked17
  | 18 => exact checked18
  | 19 => exact checked19
  | 20 => exact checked20
  | 21 => exact checked21
  | 22 => exact checked22
  | 23 => exact checked23
  | 24 => exact checked24
  | 25 => exact checked25
  | 26 => exact checked26
  | 27 => exact checked27
  | 28 => exact checked28
  | 29 => exact checked29
  | 30 => exact checked30
  | 31 => exact checked31
  | 32 => exact checked32
  | 33 => exact checked33
  | 34 => exact checked34
  | 35 => exact checked35
  | 36 => exact checked36
  | 37 => exact checked37
  | 38 => exact checked38
  | 39 => exact checked39
  | 40 => exact checked40
  | 41 => exact checked41
  | 42 => exact checked42
  | 43 => exact checked43
  | 44 => exact checked44
  | 45 => exact checked45
  | 46 => exact checked46
  | 47 => exact checked47
  | 48 => exact checked48
  | 49 => exact checked49
  | k+50 => omega

theorem saved_eq {n : ℕ} (h : n < 5000) : saved n = mass n := by
  have hx := scan_elim (f:=fun m => decide (readRow (buckets (n/100)) m = rapid (100*(n/100)+m)))
    (allChecked (n/100) (by omega)) (show n%100 < 100 by omega)
  rw [decide_eq_true_eq,show 100*(n/100)+n%100=n by omega,rapid_eq] at hx
  exact hx
end Wits.Gaussian.V14.RayProof.Midpoint.Compact
