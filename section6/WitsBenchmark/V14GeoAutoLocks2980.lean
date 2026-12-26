/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks2740

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks2980 : inspectAll (fun n => ticketOK (lockAt (2980+n))) 240 = true := by decide +kernel

theorem lockProof3220 (n : ℕ) (hn : n < 3220) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 2980 with h|h
  · exact lockProof2980 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (2980+m))) checkLocks2980 (by omega : n-2980 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
