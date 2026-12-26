/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoMargin41

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem marginBlock52 : inspectAll (fun n => cutDigit (52+n)) 11 = true := by decide +kernel

theorem marginProof63 (n : ℕ) (hn : n < 63) : cutDigit n = true := by
  rcases lt_or_ge n 52 with h|h
  · exact marginProof52 n h
  have ht := inspect_spec (fun m => cutDigit (52+m)) marginBlock52 (by omega : n-52 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
