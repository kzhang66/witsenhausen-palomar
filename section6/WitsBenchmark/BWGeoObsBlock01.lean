/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObs
public import WitsBenchmark.BWGeoSheet15

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill1 : inspectAll (fun n => obsCheck (1+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof4 (n : ℕ) (hn : n < 4) : obsCheck n = true := by
  rcases lt_or_ge n 1 with h|h
  · exact obsProof1 n h
  have ht := inspect_spec (fun m => obsCheck (1+m)) blockBill1 (by omega : n-1 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
