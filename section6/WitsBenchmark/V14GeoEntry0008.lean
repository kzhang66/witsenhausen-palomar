/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntryBook

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries8 : inspectAll (fun n => entryTest (8+n)) 9 = true := by decide +kernel

theorem throughEntry17 (n : ℕ) (hn : n < 17) : entryTest n = true := by
  rcases lt_or_ge n 8 with h|h
  · exact throughEntry8 n h
  have ht := inspect_spec (fun m => entryTest (8+m)) checkEntries8 (by omega : n-8 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
