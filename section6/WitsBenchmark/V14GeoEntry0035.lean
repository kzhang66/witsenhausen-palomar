/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0026

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries35 : inspectAll (fun n => entryTest (35+n)) 9 = true := by decide +kernel

theorem throughEntry44 (n : ℕ) (hn : n < 44) : entryTest n = true := by
  rcases lt_or_ge n 35 with h|h
  · exact throughEntry35 n h
  have ht := inspect_spec (fun m => entryTest (35+m)) checkEntries35 (by omega : n-35 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
