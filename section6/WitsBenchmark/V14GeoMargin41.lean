/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoMargin30

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem marginBlock41 : inspectAll (fun n => cutDigit (41+n)) 11 = true := by decide +kernel

theorem marginProof52 (n : ℕ) (hn : n < 52) : cutDigit n = true := by
  rcases lt_or_ge n 41 with h|h
  · exact marginProof41 n h
  have ht := inspect_spec (fun m => cutDigit (41+m)) marginBlock41 (by omega : n-41 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
