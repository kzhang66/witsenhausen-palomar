/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPay33

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay44 : inspectAll (fun n => regionPay (44+n)) 11 = true := by decide +kernel

theorem checkedPay55 (n : ℕ) (hn : n < 55) : regionPay n = true := by
  rcases lt_or_ge n 44 with h|h
  · exact checkedPay44 n h
  have ht := inspect_spec (fun m => regionPay (44+m)) okPay44 (by omega : n-44 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
