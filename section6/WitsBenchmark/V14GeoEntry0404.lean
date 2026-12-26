/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0395

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries404 : inspectAll (fun n => entryTest (404+n)) 9 = true := by decide +kernel

theorem throughEntry413 (n : ℕ) (hn : n < 413) : entryTest n = true := by
  rcases lt_or_ge n 404 with h|h
  · exact throughEntry404 n h
  have ht := inspect_spec (fun m => entryTest (404+m)) checkEntries404 (by omega : n-404 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
