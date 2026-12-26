/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks0580

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks820 : inspectAll (fun n => ticketOK (lockAt (820+n))) 240 = true := by decide +kernel

theorem lockProof1060 (n : ℕ) (hn : n < 1060) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 820 with h|h
  · exact lockProof820 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (820+m))) checkLocks820 (by omega : n-820 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
