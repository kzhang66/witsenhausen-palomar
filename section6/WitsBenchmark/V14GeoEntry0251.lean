/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0242

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries251 : inspectAll (fun n => entryTest (251+n)) 9 = true := by decide +kernel

theorem throughEntry260 (n : ℕ) (hn : n < 260) : entryTest n = true := by
  rcases lt_or_ge n 251 with h|h
  · exact throughEntry251 n h
  have ht := inspect_spec (fun m => entryTest (251+m)) checkEntries251 (by omega : n-251 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
