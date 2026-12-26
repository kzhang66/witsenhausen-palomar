/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0287

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries296 : inspectAll (fun n => entryTest (296+n)) 9 = true := by decide +kernel

theorem throughEntry305 (n : ℕ) (hn : n < 305) : entryTest n = true := by
  rcases lt_or_ge n 296 with h|h
  · exact throughEntry296 n h
  have ht := inspect_spec (fun m => entryTest (296+m)) checkEntries296 (by omega : n-296 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
