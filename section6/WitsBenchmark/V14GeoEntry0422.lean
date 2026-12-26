/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0413

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries422 : inspectAll (fun n => entryTest (422+n)) 3 = true := by decide +kernel

theorem throughEntry425 (n : ℕ) (hn : n < 425) : entryTest n = true := by
  rcases lt_or_ge n 422 with h|h
  · exact throughEntry422 n h
  have ht := inspect_spec (fun m => entryTest (422+m)) checkEntries422 (by omega : n-422 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries425 : inspectAll (fun n => entryTest (425+n)) 3 = true := by decide +kernel

theorem throughEntry428 (n : ℕ) (hn : n < 428) : entryTest n = true := by
  rcases lt_or_ge n 425 with h|h
  · exact throughEntry425 n h
  have ht := inspect_spec (fun m => entryTest (425+m)) checkEntries425 (by omega : n-425 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries428 : inspectAll (fun n => entryTest (428+n)) 3 = true := by decide +kernel

theorem throughEntry431 (n : ℕ) (hn : n < 431) : entryTest n = true := by
  rcases lt_or_ge n 428 with h|h
  · exact throughEntry428 n h
  have ht := inspect_spec (fun m => entryTest (428+m)) checkEntries428 (by omega : n-428 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
