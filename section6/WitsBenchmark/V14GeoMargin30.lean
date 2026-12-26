/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoMargin19

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem marginBlock30 : inspectAll (fun n => cutDigit (30+n)) 11 = true := by decide +kernel

theorem marginProof41 (n : ℕ) (hn : n < 41) : cutDigit n = true := by
  rcases lt_or_ge n 30 with h|h
  · exact marginProof30 n h
  have ht := inspect_spec (fun m => cutDigit (30+m)) marginBlock30 (by omega : n-30 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
