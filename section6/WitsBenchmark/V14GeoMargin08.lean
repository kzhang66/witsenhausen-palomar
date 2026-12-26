/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoCutDigit

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem marginBlock8 : inspectAll (fun n => cutDigit (8+n)) 11 = true := by decide +kernel

theorem marginProof19 (n : ℕ) (hn : n < 19) : cutDigit n = true := by
  rcases lt_or_ge n 8 with h|h
  · exact inspect_spec cutDigit cutEight h
  have ht := inspect_spec (fun m => cutDigit (8+m)) marginBlock8 (by omega : n-8 < 11)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
