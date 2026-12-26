/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0278

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries287 : inspectAll (fun n => entryTest (287+n)) 9 = true := by decide +kernel

theorem throughEntry296 (n : ℕ) (hn : n < 296) : entryTest n = true := by
  rcases lt_or_ge n 287 with h|h
  · exact throughEntry287 n h
  have ht := inspect_spec (fun m => entryTest (287+m)) checkEntries287 (by omega : n-287 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
