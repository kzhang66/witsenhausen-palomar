/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0251

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries260 : inspectAll (fun n => entryTest (260+n)) 9 = true := by decide +kernel

theorem throughEntry269 (n : ℕ) (hn : n < 269) : entryTest n = true := by
  rcases lt_or_ge n 260 with h|h
  · exact throughEntry260 n h
  have ht := inspect_spec (fun m => entryTest (260+m)) checkEntries260 (by omega : n-260 < 9)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
