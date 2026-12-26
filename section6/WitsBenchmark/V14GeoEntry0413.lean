/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoEntry0404

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 16000000
set_option maxRecDepth 6500

theorem checkEntries413 : inspectAll (fun n => entryTest (413+n)) 3 = true := by decide +kernel

theorem throughEntry416 (n : ℕ) (hn : n < 416) : entryTest n = true := by
  rcases lt_or_ge n 413 with h|h
  · exact throughEntry413 n h
  have ht := inspect_spec (fun m => entryTest (413+m)) checkEntries413 (by omega : n-413 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries416 : inspectAll (fun n => entryTest (416+n)) 3 = true := by decide +kernel

theorem throughEntry419 (n : ℕ) (hn : n < 419) : entryTest n = true := by
  rcases lt_or_ge n 416 with h|h
  · exact throughEntry416 n h
  have ht := inspect_spec (fun m => entryTest (416+m)) checkEntries416 (by omega : n-416 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

theorem checkEntries419 : inspectAll (fun n => entryTest (419+n)) 3 = true := by decide +kernel

theorem throughEntry422 (n : ℕ) (hn : n < 422) : entryTest n = true := by
  rcases lt_or_ge n 419 with h|h
  · exact throughEntry419 n h
  have ht := inspect_spec (fun m => entryTest (419+m)) checkEntries419 (by omega : n-419 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
