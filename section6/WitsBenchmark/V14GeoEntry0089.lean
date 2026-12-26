/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0080

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries89 : inspectAll (fun n => entryTest (89+n)) 9 = true := by decide +kernel

theorem throughEntry98 (n : ℕ) (hn : n < 98) : entryTest n = true := by
  rcases lt_or_ge n 89 with h|h
  · exact throughEntry89 n h
  have ht := inspect_spec (fun m => entryTest (89+m)) checkEntries89 (by omega : n-89 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
