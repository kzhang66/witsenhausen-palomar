/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoMargin52

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem marginBlock63 : inspectAll (fun n => cutDigit (63+n)) 11 = true := by decide +kernel

theorem marginProof74 (n : ℕ) (hn : n < 74) : cutDigit n = true := by
  rcases lt_or_ge n 63 with h|h
  · exact marginProof63 n h
  have ht := inspect_spec (fun m => cutDigit (63+m)) marginBlock63 (by omega : n-63 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
