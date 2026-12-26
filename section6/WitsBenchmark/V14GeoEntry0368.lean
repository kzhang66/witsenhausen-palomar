/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0359

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries368 : inspectAll (fun n => entryTest (368+n)) 9 = true := by decide +kernel

theorem throughEntry377 (n : ℕ) (hn : n < 377) : entryTest n = true := by
  rcases lt_or_ge n 368 with h|h
  · exact throughEntry368 n h
  have ht := inspect_spec (fun m => entryTest (368+m)) checkEntries368 (by omega : n-368 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
