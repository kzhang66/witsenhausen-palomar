/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0134

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries143 : inspectAll (fun n => entryTest (143+n)) 9 = true := by decide +kernel

theorem throughEntry152 (n : ℕ) (hn : n < 152) : entryTest n = true := by
  rcases lt_or_ge n 143 with h|h
  · exact throughEntry143 n h
  have ht := inspect_spec (fun m => entryTest (143+m)) checkEntries143 (by omega : n-143 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
