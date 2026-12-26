/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0044

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries53 : inspectAll (fun n => entryTest (53+n)) 9 = true := by decide +kernel

theorem throughEntry62 (n : ℕ) (hn : n < 62) : entryTest n = true := by
  rcases lt_or_ge n 53 with h|h
  · exact throughEntry53 n h
  have ht := inspect_spec (fun m => entryTest (53+m)) checkEntries53 (by omega : n-53 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
