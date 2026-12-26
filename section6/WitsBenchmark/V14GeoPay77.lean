/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPay66

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem okPay77 : inspectAll (fun n => regionPay (77+n)) 2 = true := by decide +kernel

theorem checkedPay79 (n : ℕ) (hn : n < 79) : regionPay n = true := by
  rcases lt_or_ge n 77 with h|h
  · exact checkedPay77 n h
  have ht := inspect_spec (fun m => regionPay (77+m)) okPay77 (by omega : n-77 < 2)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
