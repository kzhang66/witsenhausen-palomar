/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0305

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries314 : inspectAll (fun n => entryTest (314+n)) 9 = true := by decide +kernel

theorem throughEntry323 (n : ℕ) (hn : n < 323) : entryTest n = true := by
  rcases lt_or_ge n 314 with h|h
  · exact throughEntry314 n h
  have ht := inspect_spec (fun m => entryTest (314+m)) checkEntries314 (by omega : n-314 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
