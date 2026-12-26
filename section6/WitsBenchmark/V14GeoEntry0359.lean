/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0350

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries359 : inspectAll (fun n => entryTest (359+n)) 9 = true := by decide +kernel

theorem throughEntry368 (n : ℕ) (hn : n < 368) : entryTest n = true := by
  rcases lt_or_ge n 359 with h|h
  · exact throughEntry359 n h
  have ht := inspect_spec (fun m => entryTest (359+m)) checkEntries359 (by omega : n-359 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
