/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0368

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries377 : inspectAll (fun n => entryTest (377+n)) 9 = true := by decide +kernel

theorem throughEntry386 (n : ℕ) (hn : n < 386) : entryTest n = true := by
  rcases lt_or_ge n 377 with h|h
  · exact throughEntry377 n h
  have ht := inspect_spec (fun m => entryTest (377+m)) checkEntries377 (by omega : n-377 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
