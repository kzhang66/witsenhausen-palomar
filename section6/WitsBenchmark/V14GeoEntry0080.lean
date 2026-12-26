/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0071

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries80 : inspectAll (fun n => entryTest (80+n)) 9 = true := by decide +kernel

theorem throughEntry89 (n : ℕ) (hn : n < 89) : entryTest n = true := by
  rcases lt_or_ge n 80 with h|h
  · exact throughEntry80 n h
  have ht := inspect_spec (fun m => entryTest (80+m)) checkEntries80 (by omega : n-80 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
