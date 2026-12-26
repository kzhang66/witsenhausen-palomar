/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAutoLocks1540

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 24000000
set_option maxRecDepth 6500

theorem checkLocks1780 : inspectAll (fun n => ticketOK (lockAt (1780+n))) 240 = true := by decide +kernel

theorem lockProof2020 (n : ℕ) (hn : n < 2020) : ticketOK (lockAt n) = true := by
  rcases lt_or_ge n 1780 with h|h
  · exact lockProof1780 n h
  have ht := inspect_spec (fun m => ticketOK (lockAt (1780+m))) checkLocks1780 (by omega : n-1780 < 240)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
