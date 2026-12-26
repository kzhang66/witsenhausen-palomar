/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock58

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill61 : inspectAll (fun n => obsCheck (61+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof64 (n : ℕ) (hn : n < 64) : obsCheck n = true := by
  rcases lt_or_ge n 61 with h|h
  · exact obsProof61 n h
  have ht := inspect_spec (fun m => obsCheck (61+m)) blockBill61 (by omega : n-61 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
