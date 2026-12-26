/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPay11

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay22 : inspectAll (fun n => regionPay (22+n)) 11 = true := by decide +kernel

theorem checkedPay33 (n : ℕ) (hn : n < 33) : regionPay n = true := by
  rcases lt_or_ge n 22 with h|h
  · exact checkedPay22 n h
  have ht := inspect_spec (fun m => regionPay (22+m)) okPay22 (by omega : n-22 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
