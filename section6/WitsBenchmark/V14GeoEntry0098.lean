/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0089

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries98 : inspectAll (fun n => entryTest (98+n)) 9 = true := by decide +kernel

theorem throughEntry107 (n : ℕ) (hn : n < 107) : entryTest n = true := by
  rcases lt_or_ge n 98 with h|h
  · exact throughEntry98 n h
  have ht := inspect_spec (fun m => entryTest (98+m)) checkEntries98 (by omega : n-98 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
