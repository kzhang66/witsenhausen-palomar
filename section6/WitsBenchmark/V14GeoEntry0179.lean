/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0170

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries179 : inspectAll (fun n => entryTest (179+n)) 9 = true := by decide +kernel

theorem throughEntry188 (n : ℕ) (hn : n < 188) : entryTest n = true := by
  rcases lt_or_ge n 179 with h|h
  · exact throughEntry179 n h
  have ht := inspect_spec (fun m => entryTest (179+m)) checkEntries179 (by omega : n-179 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
