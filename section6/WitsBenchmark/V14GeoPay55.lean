/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPay44

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay55 : inspectAll (fun n => regionPay (55+n)) 11 = true := by decide +kernel

theorem checkedPay66 (n : ℕ) (hn : n < 66) : regionPay n = true := by
  rcases lt_or_ge n 55 with h|h
  · exact checkedPay55 n h
  have ht := inspect_spec (fun m => regionPay (55+m)) okPay55 (by omega : n-55 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
