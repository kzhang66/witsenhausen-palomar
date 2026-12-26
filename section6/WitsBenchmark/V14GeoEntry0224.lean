/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0215

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries224 : inspectAll (fun n => entryTest (224+n)) 9 = true := by decide +kernel

theorem throughEntry233 (n : ℕ) (hn : n < 233) : entryTest n = true := by
  rcases lt_or_ge n 224 with h|h
  · exact throughEntry224 n h
  have ht := inspect_spec (fun m => entryTest (224+m)) checkEntries224 (by omega : n-224 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
