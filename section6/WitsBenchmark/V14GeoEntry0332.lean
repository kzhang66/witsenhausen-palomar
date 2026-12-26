/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0323

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries332 : inspectAll (fun n => entryTest (332+n)) 9 = true := by decide +kernel

theorem throughEntry341 (n : ℕ) (hn : n < 341) : entryTest n = true := by
  rcases lt_or_ge n 332 with h|h
  · exact throughEntry332 n h
  have ht := inspect_spec (fun m => entryTest (332+m)) checkEntries332 (by omega : n-332 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
