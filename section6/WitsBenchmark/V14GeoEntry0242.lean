/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0233

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries242 : inspectAll (fun n => entryTest (242+n)) 9 = true := by decide +kernel

theorem throughEntry251 (n : ℕ) (hn : n < 251) : entryTest n = true := by
  rcases lt_or_ge n 242 with h|h
  · exact throughEntry242 n h
  have ht := inspect_spec (fun m => entryTest (242+m)) checkEntries242 (by omega : n-242 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
