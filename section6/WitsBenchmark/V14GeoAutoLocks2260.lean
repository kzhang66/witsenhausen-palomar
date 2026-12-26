/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks2020

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks2260 : inspectAll (fun n => ticketOK (lockAt (2260+n))) 240 = true := by decide +kernel

theorem lockProof2500 (n : ℕ) (hn : n < 2500) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 2260 with h|h
  · exact lockProof2260 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (2260+m))) checkLocks2260 (by omega : n-2260 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
