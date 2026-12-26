/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0377

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries386 : inspectAll (fun n => entryTest (386+n)) 9 = true := by decide +kernel

theorem throughEntry395 (n : ℕ) (hn : n < 395) : entryTest n = true := by
  rcases lt_or_ge n 386 with h|h
  · exact throughEntry386 n h
  have ht := inspect_spec (fun m => entryTest (386+m)) checkEntries386 (by omega : n-386 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
