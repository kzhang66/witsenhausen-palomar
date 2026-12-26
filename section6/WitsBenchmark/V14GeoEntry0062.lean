/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0053

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries62 : inspectAll (fun n => entryTest (62+n)) 9 = true := by decide +kernel

theorem throughEntry71 (n : ℕ) (hn : n < 71) : entryTest n = true := by
  rcases lt_or_ge n 62 with h|h
  · exact throughEntry62 n h
  have ht := inspect_spec (fun m => entryTest (62+m)) checkEntries62 (by omega : n-62 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
