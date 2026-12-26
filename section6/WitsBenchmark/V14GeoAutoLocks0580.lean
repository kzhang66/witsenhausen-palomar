/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks0340

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks580 : inspectAll (fun n => ticketOK (lockAt (580+n))) 240 = true := by decide +kernel

theorem lockProof820 (n : ℕ) (hn : n < 820) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 580 with h|h
  · exact lockProof580 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (580+m))) checkLocks580 (by omega : n-580 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
