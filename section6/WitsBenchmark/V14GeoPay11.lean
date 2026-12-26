/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPay00

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay11 : inspectAll (fun n => regionPay (11+n)) 11 = true := by decide +kernel

theorem checkedPay22 (n : ℕ) (hn : n < 22) : regionPay n = true := by
  rcases lt_or_ge n 11 with h|h
  · exact checkedPay11 n h
  have ht := inspect_spec (fun m => regionPay (11+m)) okPay11 (by omega : n-11 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
