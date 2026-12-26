/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0332

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries341 : inspectAll (fun n => entryTest (341+n)) 9 = true := by decide +kernel

theorem throughEntry350 (n : ℕ) (hn : n < 350) : entryTest n = true := by
  rcases lt_or_ge n 341 with h|h
  · exact throughEntry341 n h
  have ht := inspect_spec (fun m => entryTest (341+m)) checkEntries341 (by omega : n-341 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
