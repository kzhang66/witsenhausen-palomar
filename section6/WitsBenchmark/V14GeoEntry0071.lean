/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0062

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries71 : inspectAll (fun n => entryTest (71+n)) 9 = true := by decide +kernel

theorem throughEntry80 (n : ℕ) (hn : n < 80) : entryTest n = true := by
  rcases lt_or_ge n 71 with h|h
  · exact throughEntry71 n h
  have ht := inspect_spec (fun m => entryTest (71+m)) checkEntries71 (by omega : n-71 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
