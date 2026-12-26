/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0017

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries26 : inspectAll (fun n => entryTest (26+n)) 9 = true := by decide +kernel

theorem throughEntry35 (n : ℕ) (hn : n < 35) : entryTest n = true := by
  rcases lt_or_ge n 26 with h|h
  · exact throughEntry26 n h
  have ht := inspect_spec (fun m => entryTest (26+m)) checkEntries26 (by omega : n-26 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
