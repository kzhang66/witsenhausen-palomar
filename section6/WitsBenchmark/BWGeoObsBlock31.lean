/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWGeoObsBlock28

@[expose] public section

namespace Wits.Gaussian.V14.Geo
set_option maxHeartbeats 8000000
set_option maxRecDepth 6500

theorem blockBill31 : inspectAll (fun n => obsCheck (31+n)) 3 = true := BW.Geo.obs_of (by decide +kernel)

theorem obsProof34 (n : ℕ) (hn : n < 34) : obsCheck n = true := by
  rcases lt_or_ge n 31 with h|h
  · exact obsProof31 n h
  have ht := inspect_spec (fun m => obsCheck (31+m)) blockBill31 (by omega : n-31 < 3)
  simpa only [Nat.add_sub_of_le h] using ht

end Wits.Gaussian.V14.Geo
