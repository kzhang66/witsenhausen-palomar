/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0107

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries116 : inspectAll (fun n => entryTest (116+n)) 9 = true := by decide +kernel

theorem throughEntry125 (n : ℕ) (hn : n < 125) : entryTest n = true := by
  rcases lt_or_ge n 116 with h|h
  · exact throughEntry116 n h
  have ht := inspect_spec (fun m => entryTest (116+m)) checkEntries116 (by omega : n-116 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
