/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks1300

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks1540 : inspectAll (fun n => ticketOK (lockAt (1540+n))) 240 = true := by decide +kernel

theorem lockProof1780 (n : ℕ) (hn : n < 1780) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 1540 with h|h
  · exact lockProof1540 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (1540+m))) checkLocks1540 (by omega : n-1540 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
