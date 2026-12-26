/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks2500

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks2740 : inspectAll (fun n => ticketOK (lockAt (2740+n))) 240 = true := by decide +kernel

theorem lockProof2980 (n : ℕ) (hn : n < 2980) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 2740 with h|h
  · exact lockProof2740 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (2740+m))) checkLocks2740 (by omega : n-2740 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
