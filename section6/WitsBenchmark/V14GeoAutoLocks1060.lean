/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks0820

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks1060 : inspectAll (fun n => ticketOK (lockAt (1060+n))) 240 = true := by decide +kernel

theorem lockProof1300 (n : ℕ) (hn : n < 1300) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 1060 with h|h
  · exact lockProof1060 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (1060+m))) checkLocks1060 (by omega : n-1060 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
