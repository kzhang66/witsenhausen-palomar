/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoKeys

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks0 : inspectAll (fun n => ticketOK (lockAt (0+n))) 100 = true := by decide +kernel

theorem lockProof100 (n : ℕ) (hn : n < 100) : ticketOK (lockAt n) = true := by
  have h : 0 ≤ n := Nat.zero_le _
  have ht := inspect_spec (fun m => ticketOK (lockAt (0+m))) checkLocks0 (by omega : n-0 < 100)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
