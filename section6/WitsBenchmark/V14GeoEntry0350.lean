/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0341

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries350 : inspectAll (fun n => entryTest (350+n)) 9 = true := by decide +kernel

theorem throughEntry359 (n : ℕ) (hn : n < 359) : entryTest n = true := by
  rcases lt_or_ge n 350 with h|h
  · exact throughEntry350 n h
  have ht := inspect_spec (fun m => entryTest (350+m)) checkEntries350 (by omega : n-350 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
