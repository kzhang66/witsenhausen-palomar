/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks0100

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks340 : inspectAll (fun n => ticketOK (lockAt (340+n))) 240 = true := by decide +kernel

theorem lockProof580 (n : ℕ) (hn : n < 580) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 340 with h|h
  · exact lockProof340 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (340+m))) checkLocks340 (by omega : n-340 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
