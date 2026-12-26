/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks1060

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks1300 : inspectAll (fun n => ticketOK (lockAt (1300+n))) 240 = true := by decide +kernel

theorem lockProof1540 (n : ℕ) (hn : n < 1540) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 1300 with h|h
  · exact lockProof1300 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (1300+m))) checkLocks1300 (by omega : n-1300 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
