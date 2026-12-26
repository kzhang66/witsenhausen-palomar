/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0296

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries305 : inspectAll (fun n => entryTest (305+n)) 9 = true := by decide +kernel

theorem throughEntry314 (n : ℕ) (hn : n < 314) : entryTest n = true := by
  rcases lt_or_ge n 305 with h|h
  · exact throughEntry305 n h
  have ht := inspect_spec (fun m => entryTest (305+m)) checkEntries305 (by omega : n-305 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
