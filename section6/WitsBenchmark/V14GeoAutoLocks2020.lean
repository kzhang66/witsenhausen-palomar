/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks1780

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks2020 : inspectAll (fun n => ticketOK (lockAt (2020+n))) 240 = true := by decide +kernel

theorem lockProof2260 (n : ℕ) (hn : n < 2260) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 2020 with h|h
  · exact lockProof2020 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (2020+m))) checkLocks2020 (by omega : n-2020 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
