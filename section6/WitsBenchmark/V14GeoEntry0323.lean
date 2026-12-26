/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0314

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries323 : inspectAll (fun n => entryTest (323+n)) 9 = true := by decide +kernel

theorem throughEntry332 (n : ℕ) (hn : n < 332) : entryTest n = true := by
  rcases lt_or_ge n 323 with h|h
  · exact throughEntry323 n h
  have ht := inspect_spec (fun m => entryTest (323+m)) checkEntries323 (by omega : n-323 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
