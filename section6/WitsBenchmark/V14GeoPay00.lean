/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPayCode
public import WitsBenchmark.V14GeoCover70

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay0 : inspectAll (fun n => regionPay (0+n)) 11 = true := by decide +kernel

theorem checkedPay11 (n : ℕ) (hn : n < 11) : regionPay n = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => regionPay (0+m)) okPay0 (by omega : n-0 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
