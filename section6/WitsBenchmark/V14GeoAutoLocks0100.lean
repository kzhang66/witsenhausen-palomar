/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoRows0000

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks100 : inspectAll (fun n => ticketOK (lockAt (100+n))) 240 = true := by decide +kernel

theorem lockProof340 (n : ℕ) (hn : n < 340) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 100 with h|h
  · exact lockProof100 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (100+m))) checkLocks100 (by omega : n-100 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
