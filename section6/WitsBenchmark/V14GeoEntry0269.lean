/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0260

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries269 : inspectAll (fun n => entryTest (269+n)) 9 = true := by decide +kernel

theorem throughEntry278 (n : ℕ) (hn : n < 278) : entryTest n = true := by
  rcases lt_or_ge n 269 with h|h
  · exact throughEntry269 n h
  have ht := inspect_spec (fun m => entryTest (269+m)) checkEntries269 (by omega : n-269 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
