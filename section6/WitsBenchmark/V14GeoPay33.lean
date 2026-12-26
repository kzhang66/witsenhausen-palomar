/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPay22

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay33 : inspectAll (fun n => regionPay (33+n)) 11 = true := by decide +kernel

theorem checkedPay44 (n : ℕ) (hn : n < 44) : regionPay n = true := by
  rcases lt_or_ge n 33 with h|h
  · exact checkedPay33 n h
  have ht := inspect_spec (fun m => regionPay (33+m)) okPay33 (by omega : n-33 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
