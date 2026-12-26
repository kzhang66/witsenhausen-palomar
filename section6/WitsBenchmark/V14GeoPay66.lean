/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPay55

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay66 : inspectAll (fun n => regionPay (66+n)) 11 = true := by decide +kernel

theorem checkedPay77 (n : ℕ) (hn : n < 77) : regionPay n = true := by
  rcases lt_or_ge n 66 with h|h
  · exact checkedPay66 n h
  have ht := inspect_spec (fun m => regionPay (66+m)) okPay66 (by omega : n-66 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
