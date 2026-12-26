/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0008

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries17 : inspectAll (fun n => entryTest (17+n)) 9 = true := by decide +kernel

theorem throughEntry26 (n : ℕ) (hn : n < 26) : entryTest n = true := by
  rcases lt_or_ge n 17 with h|h
  · exact throughEntry17 n h
  have ht := inspect_spec (fun m => entryTest (17+m)) checkEntries17 (by omega : n-17 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
