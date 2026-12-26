/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0188

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries197 : inspectAll (fun n => entryTest (197+n)) 9 = true := by decide +kernel

theorem throughEntry206 (n : ℕ) (hn : n < 206) : entryTest n = true := by
  rcases lt_or_ge n 197 with h|h
  · exact throughEntry197 n h
  have ht := inspect_spec (fun m => entryTest (197+m)) checkEntries197 (by omega : n-197 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
