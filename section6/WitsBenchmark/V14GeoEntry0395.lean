/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0386

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries395 : inspectAll (fun n => entryTest (395+n)) 9 = true := by decide +kernel

theorem throughEntry404 (n : ℕ) (hn : n < 404) : entryTest n = true := by
  rcases lt_or_ge n 395 with h|h
  · exact throughEntry395 n h
  have ht := inspect_spec (fun m => entryTest (395+m)) checkEntries395 (by omega : n-395 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
