/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoMargin08

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem marginBlock19 : inspectAll (fun n => cutDigit (19+n)) 11 = true := by decide +kernel

theorem marginProof30 (n : ℕ) (hn : n < 30) : cutDigit n = true := by
  rcases lt_or_ge n 19 with h|h
  · exact marginProof19 n h
  have ht := inspect_spec (fun m => cutDigit (19+m)) marginBlock19 (by omega : n-19 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
