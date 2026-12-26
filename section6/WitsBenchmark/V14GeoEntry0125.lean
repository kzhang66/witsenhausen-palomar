/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0116

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries125 : inspectAll (fun n => entryTest (125+n)) 9 = true := by decide +kernel

theorem throughEntry134 (n : ℕ) (hn : n < 134) : entryTest n = true := by
  rcases lt_or_ge n 125 with h|h
  · exact throughEntry125 n h
  have ht := inspect_spec (fun m => entryTest (125+m)) checkEntries125 (by omega : n-125 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
